//! From a package's commit to an entry that the verifier reads. Needs Lean 4.36.0 in `LEAN`, a clean
//! checkout, and no network: `git` is told that the package's address is a local directory.
use margin_prover::{name, Index};
use margin_verifier::check::{CONFIG, PINNED};
use margin_verifier::lists::{read_policy, Extra};
use serde_json::{json, Value};
use std::path::Path;
use std::process::Command;

const URL: &str = "https://package.invalid/tiny";

fn git(dir: &Path, args: &[&str]) -> String {
    let id = ["-c", "user.name=test", "-c", "user.email=test@package.invalid", "-c", "commit.gpgsign=false"];
    let out = Command::new("git").arg("-C").arg(dir).args(id).args(args).output().unwrap();
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    String::from_utf8(out.stdout).unwrap().trim().into()
}

#[test]
#[ignore = "needs Lean"]
fn from_a_commit_to_the_verifier() {
    let dir = std::env::temp_dir().join(format!("margin-package-{}", std::process::id()));
    let package = dir.join("tiny");
    std::fs::create_dir_all(&package).unwrap();
    let write = |n: &str, s: &str| std::fs::write(package.join(n), s).unwrap();
    // The build prints: that must not be in the entry.
    write("Tiny.lean", "/-- Of the package. -/\ntheorem Tiny.two : 1 + 1 = 2 := rfl\n#eval \"printed by the build\"\n");
    write("lakefile.toml", "name = \"tiny\"\n[[lean_lib]]\nname = \"Tiny\"\n");
    write("lake-manifest.json", r#"{"version": "1.1.0", "packagesDir": ".lake/packages", "packages": [], "name": "tiny"}"#);
    write(".gitignore", ".lake\n");
    git(&package, &["init", "-q"]);
    git(&package, &["add", "."]);
    git(&package, &["commit", "-q", "-m", "tiny"]);
    let commit = git(&package, &["rev-parse", "HEAD"]);

    let made = dir.join("made");
    let out = Command::new(env!("CARGO_BIN_EXE_margin-lists"))
        .arg("env").arg(&made)
        .args(["--lean", &std::env::var("LEAN").expect("LEAN is the path of `lean`"), "--module", "Tiny"])
        .args(["--package", &format!("{URL}@{commit}")])
        .env("GIT_CONFIG_COUNT", "1")
        .env("GIT_CONFIG_KEY_0", format!("url.file://{}.insteadOf", package.display()))
        .env("GIT_CONFIG_VALUE_0", URL)
        .output()
        .unwrap();
    let index = std::fs::read(made.join("env.index"));
    std::fs::remove_dir_all(&dir).unwrap();
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));

    // The whole output is the entry, and it is of this commit and of this index.
    let entry = serde_json::from_slice::<Value>(&out.stdout).unwrap()["entry"].take();
    assert_eq!(entry["packages"], json!([{"name": "tiny", "url": URL, "rev": commit}]));
    let index = Index::from_bytes(&index.unwrap()).unwrap();
    let hex: String = index.root().iter().map(|b| format!("{b:02x}")).collect();
    assert_eq!(entry["env_root"], hex);
    assert!(index.defines(&name("Tiny.two")) && index.defines(&name("Nat.add_comm")));

    // The verifier takes it, as it takes the entries of a release.
    let mut pinned: Value = serde_json::from_slice(PINNED).unwrap();
    pinned["pairs"] = json!([[pinned["checkers"][0]["image_id"], hex]]);
    pinned["envs"] = json!([entry]);
    let mut extra = Extra::default();
    read_policy(CONFIG, Some(pinned.to_string().as_bytes()), &mut extra).unwrap();
    assert_eq!(extra.envs[0].0, index.root());
    assert!(extra.envs[0].1.contains(&commit));
}
