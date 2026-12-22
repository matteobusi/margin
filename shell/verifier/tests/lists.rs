//! Signed lists: read when all is right, refused for each thing that is not.
use margin_run::keys::{key_hash, public_key};
use margin_run::sha256;
use margin_verifier::lists::{read_lists, read_policy, Extra, ListFiles};
use margin_verifier::sign_lists;

const KEY: [u8; 32] = [5; 32];

fn hex(b: &[u8]) -> String {
    b.iter().map(|b| format!("{b:02x}")).collect()
}

fn checkers() -> String {
    let (h, c) = ("ab".repeat(32), "cd".repeat(20));
    format!(
        r#"{{"format": 2, "default_policy": {{"require": [["k@1/{c}/{h}/{h}"]], "env_require": [["lean4@{c}"]]}},
        "checkers": [{{"image_id": "{h}", "format_version": "ce1", "status": "accepted", "status_reason": "",
        "since": "2026-12-14T00:00:00Z", "margin": {{}},
        "kernels": [{{"name": "k", "version": "1", "source": "{c}", "patches": "{h}", "config": "{h}"}}],
        "axioms": {{"allowed": ["Classical.choice", "Quot.sound", "propext"]}}, "guest_lock": "",
        "risc0": {{"version": "3.1.0", "control_root": "{h}"}}, "toolchain": {{}}, "verification": null, "rebuild": ""}}]}}"#
    )
}

fn envs() -> String {
    let (h, c) = ("ef".repeat(32), "cd".repeat(20));
    format!(
        r#"{{"format": 2, "envs": [{{"env_root": "{h}", "format_version": "ce1", "status": "revoked",
        "lean": {{"version": "4.36.0", "githash": "{c}"}}, "exporter": {{}}, "envbuild": {{}}, "packages": [],
        "lake_manifest": null, "checked_by": ["lean4@{c}"], "rebuild": ""}}]}}"#
    )
}

fn files(checkers: String, envs: String) -> ListFiles {
    let manifest = format!(
        r#"{{"format": 2, "sequence": 18, "not_after": "2027-03-14T00:00:00Z", "checkers": "{}", "envs": "{}"}}"#,
        hex(&sha256(checkers.as_bytes())),
        hex(&sha256(envs.as_bytes()))
    );
    let s = sign_lists(&KEY, manifest.as_bytes());
    let signature = format!(r#"{{"format": 2, "pk": "{}", "sig": "{}"}}"#, hex(&s.public_key), hex(&s.signature));
    ListFiles { manifest: manifest.into(), signature: signature.into(), checkers: checkers.into(), envs: envs.into() }
}

fn refused(f: &ListFiles, why: &str) {
    let e = read_lists(f, &mut Extra::default()).err().expect(why);
    assert!(e.contains(why), "{e}");
}

#[test]
fn good_lists() {
    let mut extra = Extra::default();
    let l = read_lists(&files(checkers(), envs()), &mut extra).unwrap();
    assert_eq!(l.signer, key_hash(&public_key(&KEY)));
    assert_eq!((l.lists.sequence, l.lists.images.len(), l.lists.envs.len()), (18, 1, 1));
    assert_eq!(l.lists.images[0].axioms.len(), 3);
    assert_eq!(extra.control_roots, [([0xab; 32], [0xab; 32])]);
}

#[test]
fn bad_lists() {
    let good = || files(checkers(), envs());
    // Another file, or another manifest, than the signed one.
    refused(&ListFiles { envs: b"{}".to_vec(), ..good() }, "not the one that the manifest names");
    refused(&ListFiles { manifest: b"{}".to_vec(), ..good() }, "does not verify");
    // Signed, but not in the one form.
    let c = |from: &str, to: &str| {
        assert!(checkers().contains(from));
        files(checkers().replacen(from, to, 1), envs())
    };
    refused(&c(r#""status": "accepted""#, r#""status": "fine""#), "status fine");
    refused(&c(r#""rebuild""#, r#""color": 1, "rebuild""#), "unknown field");
    refused(&c(r#""rebuild""#, r#""status": "accepted", "rebuild""#), "duplicate field");
    refused(&c(r#""status_reason": "","#, ""), "missing field");
    refused(&c(r#""format_version": "ce1""#, r#""format_version": "ce2""#), "format version");
    refused(&c(&"ab".repeat(32), &"AB".repeat(32)), "lowercase");
    refused(&c(r#"[["lean4@"#, r#"[["lean4@1/"#), "not a kernel");
}

/// Other axioms than the version's: the entry vouches for nothing (the core refuses it).
#[test]
fn other_axioms() {
    let f = files(checkers().replacen("\"propext\"", "\"sorryAx\"", 1), envs());
    assert!(read_lists(&f, &mut Extra::default()).unwrap().lists.images[0].axioms.is_empty());
}

#[test]
fn policy() {
    let c = "cd".repeat(20);
    let config = |key: &str| {
        format!(r#"{{"format": 2, "list_key": {key}, "min_sequence": 3, "require": [["lean4@{c}"]], "env_require": []}}"#)
    };
    let read = |c: String| read_policy(c.as_bytes(), None, &mut Extra::default());
    assert!(!read(config("null")).unwrap().use_lists);
    let p = read(config(&format!("\"{}\"", hex(&public_key(&KEY))))).unwrap();
    assert!(p.use_lists && p.list_key == key_hash(&public_key(&KEY)));
}
