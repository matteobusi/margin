//! From Lean's export to an accepted receipt: prove, then verify with signed lists; and what
//! the verifier refuses. See `../../README.md`.
//!
//! The files of the receipt go to `target/demo`, for `margin-verify` to read.
use margin_host::{image, prove, prove_tiny};
use margin_prover::{build, export::read, name, show, Env, Job};
use margin_run::sha256;
use margin_verifier::lists::{read_lists, read_policy, Extra, ListFiles};
use margin_verifier::{show as shown, sign_lists, verify, Published};
use risc0_zkvm::{Receipt, SuccinctReceiptVerifierParameters};

const LIST_KEY: [u8; 32] = [5; 32];
/// 2027-01-01, before the lists expire; and after.
const NOW: u64 = 1_798_761_600;
const LATER: u64 = 1_830_297_600;

fn hex(b: &[u8]) -> String {
    b.iter().map(|b| format!("{b:02x}")).collect()
}

fn lists(env_root: &[u8], image: &[u8]) -> ListFiles {
    let k = margin_nanoda::id();
    let id = [hex(&k.source), hex(&k.patches), hex(&k.config)];
    let [source, patches, config] = &id;
    let lean = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9";
    let root = hex(SuccinctReceiptVerifierParameters::default().control_root.as_bytes());
    let policy = policy_json();
    let checkers = format!(
        r#"{{"format": 2, "default_policy": {{{policy}}}, "checkers": [{{"image_id": "{}", "format_version": "ce1",
"status": "accepted", "status_reason": "", "since": "2026-12-22T00:00:00Z", "margin": {{}},
"kernels": [{{"name": "nanoda_lib", "version": "0.4.33", "source": "{source}", "patches": "{patches}", "config": "{config}"}}],
"axioms": {{"allowed": ["Classical.choice", "Quot.sound", "propext"]}}, "guest_lock": "",
"risc0": {{"version": "3.1.0", "control_root": "{root}"}}, "toolchain": {{}}, "verification": null, "rebuild": ""}}]}}"#,
        hex(image)
    );
    let envs = format!(
        r#"{{"format": 2, "envs": [{{"env_root": "{}", "format_version": "ce1", "status": "accepted",
"lean": {{"version": "4.36.0", "githash": "{lean}"}}, "exporter": {{}}, "envbuild": {{}}, "packages": [],
"lake_manifest": null, "checked_by": ["lean4@{lean}"], "rebuild": ""}}]}}"#,
        hex(env_root)
    );
    let manifest = format!(
        r#"{{"format": 2, "sequence": 1, "not_after": "2027-03-22T00:00:00Z", "checkers": "{}", "envs": "{}"}}"#,
        hex(&sha256(checkers.as_bytes())),
        hex(&sha256(envs.as_bytes()))
    );
    let s = sign_lists(&LIST_KEY, manifest.as_bytes());
    let signature = format!(r#"{{"format": 2, "pk": "{}", "sig": "{}"}}"#, hex(&s.public_key), hex(&s.signature));
    ListFiles { manifest: manifest.into(), signature: signature.into(), checkers: checkers.into(), envs: envs.into() }
}

fn policy_json() -> String {
    let k = margin_nanoda::id();
    format!(
        r#""require": [["nanoda_lib@0.4.33/{}/{}/{}"]], "env_require": [["lean4@611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"]]"#,
        hex(&k.source),
        hex(&k.patches),
        hex(&k.config)
    )
}

/// The short proof: run it before a long one.
#[test]
#[ignore = "makes a proof"]
fn versions_agree() {
    let r = prove_tiny().unwrap();
    r.verify(margin_guest_methods::MARGIN_TINY_ID).unwrap();
    assert!(r.verify(image()).is_err());
}

#[test]
#[ignore = "makes a proof"]
fn prove_and_verify() {
    // Prove.
    let all = read(&include_bytes!("../../../prover/tests/demo.ndjson")[..]).unwrap();
    let all = all.into_iter().filter(|x| show(&x.names[0]) != "bad_claim");
    let demo = ["secret_helper", "double", "double_comm"];
    let (own, env): (Vec<_>, Vec<_>) = all.partition(|x| demo.contains(&show(&x.names[0]).as_str()));
    let env = Env::new(env).unwrap();
    let job = Job {
        image: image(),
        env: &env,
        own,
        deps: &[],
        exports: vec![name("double_comm")],
        secret: &[1; 32],
        module: "Demo",
        note: "a first receipt",
        public: true,
        salt: [9; 32],
    };
    let built = build(job).unwrap();
    let receipt: Receipt = prove(&built.run, &[]).unwrap();

    let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../target/demo");
    std::fs::create_dir_all(&dir).unwrap();
    let write = |n: &str, b: &[u8]| std::fs::write(dir.join(n), b).unwrap();
    write("receipt.bin", &bincode::serialize(&receipt).unwrap());

    // Publish: the leaves in their order.
    let input = &built.run.input;
    let leaves = input.iface.iter().map(|p| input.items[*p].clone()).collect();
    let published = Published { journal: built.run.journal.clone(), leaves };

    // Verify.
    let files = lists(&env.root(), &image());
    let config = |key: [u8; 32]| {
        let pk = hex(&margin_run::keys::public_key(&key));
        format!(r#"{{"format": 2, "list_key": "{pk}", "min_sequence": 1, {}}}"#, policy_json())
    };
    let mut extra = Extra::default();
    let l = read_lists(&files, &mut extra).unwrap();
    let policy = read_policy(config(LIST_KEY).as_bytes(), None, &mut extra).unwrap();
    verify(&policy, Some(&l), &extra, NOW, &receipt, &published).unwrap();
    let text = shown::leaves(&published.leaves);
    println!("{text}");
    assert!(text.contains("theorem double_comm†") && !text.contains("secret_helper"));

    write("config.json", config(LIST_KEY).as_bytes());
    write("published.bin", &postcard::to_allocvec(&published).unwrap());
    write("manifest.json", &files.manifest);
    write("manifest.sig.json", &files.signature);
    write("checkers.json", &files.checkers);
    write("envs.json", &files.envs);

    // Refuse.
    let check = |l, now, r: &Receipt, p: &Published| verify(&policy, l, &extra, now, r, p).unwrap_err();
    assert_eq!(check(None, NOW, &receipt, &published), "Signed");
    assert_eq!(check(Some(&l), LATER, &receipt, &published), "Recent");
    let mut p = published.clone();
    p.leaves.pop();
    assert_eq!(check(Some(&l), NOW, &receipt, &p), "AllLeaves");
    let mut p = published.clone();
    p.leaves[0].axioms.push(name("Quot.sound"));
    assert_eq!(check(Some(&l), NOW, &receipt, &p), "AllLeaves");
    let mut p = published.clone();
    p.journal.note = b"another note".to_vec();
    assert_eq!(check(Some(&l), NOW, &receipt, &p), "ReceiptOK");
    // The receipt says the other note too: the proof does not.
    let mut r = receipt.clone();
    r.journal.bytes = margin_run::journal_bytes(&p.journal);
    assert_eq!(check(Some(&l), NOW, &r, &p), "ReceiptOK");
    let other = read_policy(config([6; 32]).as_bytes(), None, &mut Extra::default()).unwrap();
    assert_eq!(verify(&other, Some(&l), &extra, NOW, &receipt, &published).unwrap_err(), "Signed");
    let mut extra = Extra::default();
    let l = read_lists(&lists(&[0; 32], &image()), &mut extra).unwrap();
    assert_eq!(verify(&policy, Some(&l), &extra, NOW, &receipt, &published).unwrap_err(), "EnvListed");
    let l = read_lists(&lists(&env.root(), &[0; 32]), &mut extra).unwrap();
    assert_eq!(verify(&policy, Some(&l), &extra, NOW, &receipt, &published).unwrap_err(), "ImageListed");
}
