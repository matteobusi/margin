//! `margin-lists`: makes the trust lists from one file for each entry, and signs them.
//! See `../README.md`.
use margin_core::data::Status;
use margin_core::encode::KernelId;
use margin_run::sha256;
use margin_verifier::lists::{read_lists, read_unsigned, Extra, ListFiles};
use margin_verifier::sign_lists;
use risc0_zkvm::SuccinctReceiptVerifierParameters;
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};

mod env;
mod key;
mod pin;

const USAGE: &str = "usage:
  margin-lists env NEW-DIR --lean LEAN --module MODULE [--package URL@COMMIT] [--cache yes]
                   [--export FILE]                                            > DIR/envs/NAME.json
  margin-lists image NEW-DIR --release NAME --since INSTANT                   > DIR/images/NAME.json
  margin-lists make DIR --sequence N --not-after INSTANT
  margin-lists sign DIR --key PRIVATE-KEY --public LIST-KEY.json
  margin-lists pin NEW-DIR --lean LEAN --module MODULE [--package URL@COMMIT] [--cache yes]

`--package`: MODULE is of that commit, for example of Mathlib. This runs the code of its packages.
`--cache yes`: take Mathlib's build from its servers, in place of building it. The entry then says so:
Lean checks all proofs again, but not that the definitions are those of the source.";

/// The top directory of these sources.
const ROOT: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../..");

type Error = String;

/// A file of `envs/`: the entry, and what is not published: the kernels that add the names that
/// Lean adds, for each nested block of the environment (A6).
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Source {
    entry: Value,
    nested_blocks: Vec<String>,
}

fn pretty(v: &Value) -> String {
    serde_json::to_string_pretty(v).expect("JSON")
}

fn hex(b: &[u8]) -> String {
    b.iter().map(|b| format!("{b:02x}")).collect()
}

fn id_text(k: &KernelId) -> String {
    let text = String::from_utf8_lossy;
    format!("{}@{}/{}/{}/{}", text(&k.name), text(&k.version), hex(&k.source), hex(&k.patches), hex(&k.config))
}

/// The kernel that this program contains.
fn kernel_id() -> String {
    id_text(&margin_nanoda::id())
}

/// The commit of these sources. An error if they are changed since.
fn commit() -> Result<String, Error> {
    let git = |args: &[&str]| -> Result<String, Error> {
        let out = Command::new("git").args(["-C", ROOT]).args(args).output().map_err(|e| format!("git: {e}"))?;
        if !out.status.success() {
            return Err(String::from_utf8_lossy(&out.stderr).into());
        }
        Ok(String::from_utf8_lossy(&out.stdout).trim().into())
    };
    let changed = git(&["status", "--porcelain", "--", "core", "shell", "third_party"])?;
    if !changed.is_empty() {
        return Err(format!("commit these files first: an entry names the commit that made it\n{changed}"));
    }
    git(&["rev-parse", "HEAD"])
}

fn read(path: impl AsRef<Path>) -> Result<Vec<u8>, Error> {
    std::fs::read(&path).map_err(|e| format!("{}: {e}", path.as_ref().display()))
}

fn json_file(path: &Path) -> Result<Value, Error> {
    serde_json::from_slice(&read(path)?).map_err(|e| format!("{}: {e}", path.display()))
}

/// The JSON files of a directory, by name.
fn entries(dir: &Path) -> Result<Vec<PathBuf>, Error> {
    let files = std::fs::read_dir(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    let mut files: Vec<_> = files.map(|f| f.map(|f| f.path())).collect::<Result<_, _>>().map_err(|e| e.to_string())?;
    files.retain(|f| f.extension().is_some_and(|x| x == "json"));
    files.sort();
    Ok(files)
}

/// The entry of the guest of this commit, which it builds in `dir`.
fn image(dir: &Path, release: &str, since: &str) -> Result<Value, Error> {
    let id = risc0_zkvm::compute_image_id(&read(pin::guest(dir)?)?).map_err(|e| format!("the guest: {e}"))?;
    let k = margin_nanoda::id();
    let text = |b: &[u8]| String::from_utf8_lossy(b).into_owned();
    let root = SuccinctReceiptVerifierParameters::default().control_root;
    Ok(json!({
        "image_id": hex(id.as_bytes()),
        "format_version": "ce1",
        "status": "accepted",
        "status_reason": "",
        "since": since,
        "margin": {"release": release, "commit": commit()?},
        "kernels": [{
            "name": text(&k.name), "version": text(&k.version),
            "source": hex(&k.source), "patches": hex(&k.patches), "config": hex(&k.config),
        }],
        "axioms": {"allowed": ["Classical.choice", "Quot.sound", "propext"]},
        "guest_lock": hex(&sha256(include_bytes!("../../zkvm/guest/Cargo.lock"))),
        "risc0": {"version": risc0_zkvm::VERSION, "control_root": hex(root.as_bytes())},
        "toolchain": {"rust": "1.97.0", "docker": include_str!("../../zkvm/methods/docker-tag").trim()},
        "verification": null,
        "rebuild": "MARGIN_REPRODUCIBLE=1 cargo build --release -p margin-guest-methods, in shell/zkvm",
    }))
}

fn files(dir: &Path, signature: Vec<u8>) -> Result<ListFiles, Error> {
    let file = |n: &str| read(dir.join(n));
    Ok(ListFiles { manifest: file("manifest.json")?, signature, checkers: file("checkers.json")?, envs: file("envs.json")? })
}

/// Make `checkers.json`, `envs.json` and `manifest.json` from the entries and `policy.json`.
fn make(dir: &Path, sequence: u64, not_after: &str) -> Result<String, Error> {
    let images = entries(&dir.join("images"))?.iter().map(|f| json_file(f)).collect::<Result<Vec<_>, _>>()?;
    let mut envs = Vec::new();
    let mut tested = Vec::new();
    for f in entries(&dir.join("envs"))? {
        let s: Source = serde_json::from_slice(&read(&f)?).map_err(|e| format!("{}: {e}", f.display()))?;
        envs.push(s.entry);
        tested.push((f, s.nested_blocks));
    }
    let text = |v: Value| pretty(&v) + "\n";
    let checkers = text(json!({"format": 2, "default_policy": json_file(&dir.join("policy.json"))?, "checkers": images}));
    let envs = text(json!({"format": 2, "envs": envs}));
    let manifest = text(json!({
        "format": 2, "sequence": sequence, "not_after": not_after,
        "checkers": hex(&sha256(checkers.as_bytes())), "envs": hex(&sha256(envs.as_bytes())),
    }));
    // The verifier reads them.
    let new = ListFiles { manifest: manifest.into(), signature: vec![], checkers: checkers.into(), envs: envs.into() };
    let l = read_unsigned(&new, &mut Extra::default())?;
    let mut ids: Vec<_> = l.images.iter().map(|i| i.image).collect();
    let mut roots: Vec<_> = l.envs.iter().map(|e| e.root).collect();
    let count = (ids.len(), roots.len());
    (ids.sort(), roots.sort(), ids.dedup(), roots.dedup());
    if count != (ids.len(), roots.len()) {
        return Err("an entry is there twice".into());
    }
    // A6, nested blocks: each image's kernels were tested on each environment.
    let revoked = |s: &Status| matches!(s, Status::Revoked);
    for (e, (file, tested)) in l.envs.iter().zip(&tested).filter(|(e, _)| !revoked(&e.status)) {
        for i in l.images.iter().filter(|i| i.format == e.format && !revoked(&i.status)) {
            if let Some(k) = i.kernels.iter().map(id_text).find(|k| !tested.contains(k)) {
                return Err(format!("{}: its nested blocks were not tested with {k}", file.display()));
            }
        }
    }
    if let Ok(old) = json_file(&dir.join("manifest.json")) {
        if old["sequence"].as_u64().is_none_or(|n| n >= sequence) {
            return Err(format!("the sequence must be larger than {}", old["sequence"]));
        }
    }
    let write = |n: &str, b: &[u8]| std::fs::write(dir.join(n), b).map_err(|e| format!("{n}: {e}"));
    write("checkers.json", &new.checkers)?;
    write("envs.json", &new.envs)?;
    write("manifest.json", &new.manifest)?;
    // The old signature is not of these.
    match std::fs::remove_file(dir.join("manifest.sig.json")) {
        Err(e) if e.kind() != std::io::ErrorKind::NotFound => return Err(e.to_string()),
        _ => Ok(format!("{} images, {} environments: read the files, then sign them", l.images.len(), l.envs.len())),
    }
}

/// Sign `manifest.json`, and check that a verifier with the public key reads the lists.
fn sign(dir: &Path, key: &str, public: &Path) -> Result<String, Error> {
    let unsigned = files(dir, vec![])?;
    read_unsigned(&unsigned, &mut Extra::default())?;
    let public = json_file(public)?["pk"].as_str().ok_or("no field `pk` in the public key")?.to_string();
    let secret = String::from_utf8(read(key)?).map_err(|_| "the key file is not text")?;
    let s = sign_lists(&key::seed(&secret)?, &unsigned.manifest);
    if hex(&s.public_key) != public {
        return Err("the private key is not that of the public key".into());
    }
    let signature = json!({"format": 2, "pk": hex(&s.public_key), "sig": hex(&s.signature)}).to_string() + "\n";
    let signed = ListFiles { signature: signature.clone().into(), ..unsigned };
    let l = read_lists(&signed, &mut Extra::default())?;
    std::fs::write(dir.join("manifest.sig.json"), signature).map_err(|e| e.to_string())?;
    Ok(format!("signed: sequence {}, SHA-256 {}", l.lists.sequence, hex(&sha256(&signed.manifest))))
}

fn go() -> Result<String, Error> {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let [command, file, options @ ..] = &args[..] else { return Err(USAGE.into()) };
    if options.chunks(2).any(|o| o.len() != 2) {
        return Err(USAGE.into());
    }
    let known: &[&str] = match command.as_str() {
        "env" => &["--lean", "--module", "--package", "--cache", "--export"],
        "image" => &["--release", "--since"],
        "pin" => &["--lean", "--module", "--package", "--cache"],
        "make" => &["--sequence", "--not-after"],
        "sign" => &["--key", "--public"],
        _ => return Err(USAGE.into()),
    };
    if options.chunks(2).any(|o| !known.contains(&o[0].as_str())) {
        return Err(USAGE.into());
    }
    let option = |n: &str| options.chunks(2).find(|o| o[0] == n).map(|o| o[1].as_str());
    let need = |n: &str| option(n).ok_or_else(|| format!("{n} is missing\n{USAGE}"));
    let path = Path::new(file);
    let cache = match option("--cache") {
        None => false,
        Some("yes") => true,
        Some(_) => return Err(USAGE.into()),
    };
    if cache && option("--package").is_none() {
        return Err("--cache needs --package".into());
    }
    match command.as_str() {
        "env" => {
            let s = pin::env(path, need("--lean")?, need("--module")?, option("--package"), cache, option("--export"))?;
            Ok(pretty(&json!(s)))
        }
        "image" => Ok(pretty(&image(&pin::new_dir(path)?, need("--release")?, need("--since")?)?)),
        "pin" => pin::pin(path, need("--lean")?, need("--module")?, option("--package"), cache),
        "make" => {
            make(path, need("--sequence")?.parse().map_err(|_| "--sequence is not a number")?, need("--not-after")?)
        }
        _ => sign(path, need("--key")?, Path::new(need("--public")?)),
    }
}

fn main() -> ExitCode {
    match go() {
        Ok(s) => {
            println!("{s}");
            ExitCode::SUCCESS
        }
        Err(e) => {
            eprintln!("{e}");
            ExitCode::FAILURE
        }
    }
}

/// Lists of one image and one environment: what `make` and `sign` refuse.
#[test]
fn make_and_sign() {
    let dir = std::env::temp_dir().join(format!("margin-lists-{}", std::process::id()));
    let write = |n: &str, v: &Value| std::fs::write(dir.join(n), v.to_string()).unwrap();
    std::fs::create_dir_all(dir.join("images")).unwrap();
    std::fs::create_dir_all(dir.join("envs")).unwrap();
    let k = margin_nanoda::id();
    let commit = "cd".repeat(20);
    let image = json!({
        "image_id": "ab".repeat(32), "format_version": "ce1", "status": "accepted", "status_reason": "",
        "since": "2026-12-22T00:00:00Z", "margin": {},
        "kernels": [{"name": "nanoda_lib", "version": "0.4.33", "source": hex(&k.source), "patches": hex(&k.patches), "config": hex(&k.config)}],
        "axioms": {"allowed": ["Classical.choice", "Quot.sound", "propext"]}, "guest_lock": "",
        "risc0": {"version": "3.1.0", "control_root": "ab".repeat(32)}, "toolchain": {}, "verification": null, "rebuild": "",
    });
    let env = |tested: &[String]| json!({"nested_blocks": tested, "entry": {
        "env_root": "ef".repeat(32), "format_version": "ce1", "status": "accepted",
        "lean": {"version": "4.36.0", "githash": commit}, "exporter": {}, "envbuild": {}, "packages": [],
        "lake_manifest": null, "checked_by": [format!("lean4@{commit}")], "rebuild": "",
    }});
    write("policy.json", &json!({"require": [[kernel_id()]], "env_require": [[format!("lean4@{commit}")]]}));
    write("images/a.json", &image);
    write("envs/a.json", &env(&[]));
    let make = |n| make(&dir, n, "2027-03-22T00:00:00Z");
    assert!(make(1).unwrap_err().contains("not tested"));
    write("envs/a.json", &env(&[kernel_id()]));
    make(1).unwrap();
    assert!(make(1).unwrap_err().contains("sequence"));
    write("images/b.json", &image);
    assert!(make(2).unwrap_err().contains("twice"));
    // A public key in place of the private one; then the private key of another.
    let secret = [5; 32];
    let public = |k: &[u8; 32]| json!({"format": 2, "pk": hex(&margin_run::keys::public_key(k))});
    write("list-key.json", &public(&secret));
    write("other-key.json", &public(&[6; 32]));
    std::fs::write(dir.join("key.pem"), key::pem(&secret)).unwrap();
    std::fs::write(dir.join("public.pem"), key::pem(&secret).replace("PRIVATE", "PUBLIC")).unwrap();
    let sign = |k: &str, p: &str| sign(&dir, dir.join(k).to_str().unwrap(), &dir.join(p));
    assert!(sign("public.pem", "list-key.json").unwrap_err().contains("not a private key"));
    assert!(sign("key.pem", "other-key.json").unwrap_err().contains("not that of the public key"));
    sign("key.pem", "list-key.json").unwrap();
    let signature = || read(dir.join("manifest.sig.json"));
    let l = read_lists(&files(&dir, signature().unwrap()).unwrap(), &mut Extra::default()).unwrap();
    assert_eq!(l.signer, margin_run::keys::key_hash(&margin_run::keys::public_key(&secret)));
    // New lists have no signature.
    std::fs::remove_file(dir.join("images/b.json")).unwrap();
    make(2).unwrap();
    assert!(signature().is_err());
    std::fs::remove_dir_all(&dir).unwrap();
}
