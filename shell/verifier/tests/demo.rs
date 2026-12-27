//! The published demo (`../../demo`): accepted; and refused for each thing that is changed.
use margin_core::ce::Name;
use margin_verifier::lists::{read_lists, read_policy, Extra, ListFiles, Policy, SignedLists};
use margin_verifier::{file::split, show, sign_lists, verify, Published};
use risc0_zkvm::Receipt;

/// 2027-01-01, before the lists expire; and after.
const NOW: u64 = 1_798_761_600;
const LATER: u64 = 1_830_297_600;
/// The public test key that signs the demo's lists.
const LIST_KEY: [u8; 32] = [5; 32];

fn file(n: &str) -> Vec<u8> {
    std::fs::read(format!("{}/../demo/{n}", env!("CARGO_MANIFEST_DIR"))).unwrap()
}

fn text(n: &str) -> String {
    String::from_utf8(file(n)).unwrap()
}

fn hex(b: &[u8]) -> String {
    b.iter().map(|b| format!("{b:02x}")).collect()
}

/// The demo's lists with `from` in place of `to`, signed again.
fn lists(from: &str, to: &str, extra: &mut Extra) -> SignedLists {
    let [checkers, envs] = ["checkers.json", "envs.json"].map(|n| text(n).replace(from, to));
    let manifest = text("manifest.json")
        .replace(&hex(&margin_run::sha256(&file("checkers.json"))), &hex(&margin_run::sha256(checkers.as_bytes())))
        .replace(&hex(&margin_run::sha256(&file("envs.json"))), &hex(&margin_run::sha256(envs.as_bytes())));
    let s = sign_lists(&LIST_KEY, manifest.as_bytes());
    let signature = format!(r#"{{"format": 2, "pk": "{}", "sig": "{}"}}"#, hex(&s.public_key), hex(&s.signature));
    let f = ListFiles { manifest: manifest.into(), signature: signature.into(), checkers: checkers.into(), envs: envs.into() };
    read_lists(&f, extra).unwrap()
}

fn policy(config: &str) -> Policy {
    read_policy(config.as_bytes(), None, &mut Extra::default()).unwrap()
}

#[test]
fn accepted_and_refused() {
    let mut extra = Extra::default();
    let f = ListFiles {
        manifest: file("manifest.json"),
        signature: file("manifest.sig.json"),
        checkers: file("checkers.json"),
        envs: file("envs.json"),
    };
    let l = read_lists(&f, &mut extra).unwrap();
    let config = text("config.json");
    let good = policy(&config);
    let demo = file("receipt.margin");
    let (receipt, published) = split(&demo).unwrap();
    let receipt: Receipt = bincode::deserialize(receipt).unwrap();
    let published: Published = postcard::from_bytes(published).unwrap();

    assert_eq!(verify(&good, Some(&l), &extra, NOW, &receipt, &published), Ok(()));
    let shown = show::leaves(&published.leaves);
    assert!(shown.contains("theorem double_comm†") && !shown.contains("secret_helper"));

    let check = |l, now, r: &Receipt, p: &Published| verify(&good, l, &extra, now, r, p).unwrap_err();
    assert_eq!(check(None, NOW, &receipt, &published), "Signed");
    assert_eq!(check(Some(&l), LATER, &receipt, &published), "Recent");
    let mut p = published.clone();
    p.leaves.pop();
    assert_eq!(check(Some(&l), NOW, &receipt, &p), "AllLeaves");
    let mut p = published.clone();
    p.leaves[0].axioms.push(Name::Str(Box::new(Name::Anonymous), b"propext".to_vec()));
    assert_eq!(check(Some(&l), NOW, &receipt, &p), "AllLeaves");
    let mut p = published.clone();
    p.journal.note = b"another note".to_vec();
    assert_eq!(check(Some(&l), NOW, &receipt, &p), "ReceiptOK");
    // The receipt says the other note too: the proof does not.
    let mut r = receipt.clone();
    r.journal.bytes = margin_run::journal_bytes(&p.journal);
    assert_eq!(check(Some(&l), NOW, &r, &p), "ReceiptOK");

    // Another list key; lists without this environment, without this image, and with it revoked.
    let j = &published.journal;
    let key = |k| hex(&margin_run::keys::public_key(k));
    let other = policy(&config.replace(&key(&LIST_KEY), &key(&[6; 32])));
    assert_eq!(verify(&other, Some(&l), &extra, NOW, &receipt, &published), Err("Signed".into()));
    let none = "00".repeat(32);
    for (from, to, why) in [
        (hex(&j.env), none.as_str(), "EnvListed"),
        (hex(&j.self_id), none.as_str(), "ImageListed"),
        ("\"accepted\"".into(), "\"revoked\"", "ImageListed"),
    ] {
        let mut extra = Extra::default();
        let l = lists(&from, to, &mut extra);
        assert_eq!(verify(&good, Some(&l), &extra, NOW, &receipt, &published), Err(why.into()), "{from}");
    }
}

#[test]
fn accepted_with_the_entries_of_this_release() {
    use margin_verifier::check::check_release;
    let demo = file("receipt.margin");
    let published = split(&demo).unwrap().1.len();
    assert!(check_release(&demo).unwrap().words(false).contains("theorem double_comm†1 "));
    // Of what is published, of RISC Zero's receipt, and of the file's head.
    let end = demo.len();
    for i in [end - published, end - published / 2, end - 1, 1000, end - published - 1, 17, 0] {
        let mut d = demo.clone();
        d[i] ^= 1;
        assert!(check_release(&d).is_err(), "byte {i}");
    }
}

/// A receipt that v0.1.0-preview.3 made, and accepted. Its RISC Zero (3.1.0) could be made to prove false
/// statements (GHSA-2hwm-f3w3-mqh4), so no receipt of that time counts: its program is revoked, and
/// RISC Zero's verifier refuses it too, whatever the entries say.
#[test]
fn receipts_of_older_releases_are_refused() {
    use margin_verifier::check::{check_release, CONFIG, PINNED};
    let old = include_bytes!("preview3.margin");
    let e = check_release(old).err().unwrap();
    assert!(e.starts_with("ReceiptOK: ") && e.contains("revoked") && e.contains("GHSA-2hwm-f3w3-mqh4"), "{e}");

    let (receipt, published) = split(old).unwrap();
    let receipt: Receipt = bincode::deserialize(receipt).unwrap();
    let published: Published = postcard::from_bytes(published).unwrap();
    // RISC Zero refuses the proof, and apart from that, no accepted entry has its program.
    assert!(receipt.verify(published.journal.self_id).is_err());
    let policy = read_policy(CONFIG, Some(PINNED), &mut Extra::default()).unwrap();
    let mine: Vec<_> = policy.pinned_images.iter().filter(|i| i.image == published.journal.self_id).collect();
    assert!(!mine.is_empty() && mine.iter().all(|i| matches!(i.status, margin_core::data::Status::Revoked)));
    assert!(policy.pairs.iter().all(|p| p.image != published.journal.self_id));
    // As if nobody had revoked it.
    let entries = String::from_utf8(PINNED.to_vec()).unwrap().replace("\"revoked\"", "\"accepted\"");
    let mut extra = Extra::default();
    let policy = read_policy(CONFIG, Some(entries.as_bytes()), &mut extra).unwrap();
    assert_eq!(verify(&policy, None, &extra, NOW, &receipt, &published), Err("ReceiptOK".into()));
    // Nor if the entry also named the new control root.
    extra.control_roots.clear();
    assert_eq!(verify(&policy, None, &extra, NOW, &receipt, &published), Err("ReceiptOK".into()));
}
