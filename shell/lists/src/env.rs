//! The entry of an environment, after the checks that A6 asks for (`docs/trust-lists-v2.md`,
//! "`envs.json`"). Each failure is an error: then the environment must not be listed.
use crate::{commit, hex, Source};
use margin_core::ce::{self, name_eq, Decl, Name};
use margin_prover::export::{read_with_meta, Exported};
use margin_prover::{bytes, show, Env};
use serde::Deserialize;
use serde_json::{json, Value};
use std::io::{BufRead, BufReader};
use std::path::Path;
use std::process::{Command, Stdio};

type Error = String;

/// Lean's own list of what its kernel added: this program, next to `Cargo.toml`.
const CHECK: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/Check.lean");

/// A line of `Check.lean`.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Checked {
    names: Vec<Vec<Value>>,
    axioms: Vec<Vec<Value>>,
}

fn name(parts: &[Value]) -> Result<Name, Error> {
    parts.iter().try_fold(Name::Anonymous, |p, x| match x {
        Value::String(s) => Ok(Name::Str(Box::new(p), s.as_bytes().to_vec())),
        x => {
            let n = x.as_u64().and_then(|n| n.try_into().ok()).ok_or_else(|| format!("part of a name: {x}"))?;
            Ok(Name::Num(Box::new(p), n))
        }
    })
}

fn encoded(l: &[Vec<Value>]) -> Result<Vec<Vec<u8>>, Error> {
    l.iter().map(|n| Ok(bytes(&name(n)?))).collect()
}

/// Lean's kernel accepts every declaration of the export, and for each one Lean finds the names
/// and the axioms that `env` commits. Gives the commit of that Lean.
fn lean_agrees(lean: &str, export: &Path, env: &Env) -> Result<String, Error> {
    let mut child = Command::new(lean)
        .args(["--run", CHECK])
        .arg(export)
        .stdout(Stdio::piped())
        .spawn()
        .map_err(|e| format!("{lean}: {e}"))?;
    let mut lines = BufReader::new(child.stdout.take().expect("piped")).lines();
    let mut next = || lines.next().transpose().map_err(|e| e.to_string());
    let first: Value = serde_json::from_str(&next()?.ok_or("Lean refuses the export")?).map_err(|e| e.to_string())?;
    let githash = first["githash"].as_str().ok_or("Lean did not say its commit")?.to_string();
    for (x, _) in env.decls() {
        let line = next()?.ok_or_else(|| format!("Lean stopped before {}", show(&x.names[0])))?;
        let lean: Checked = serde_json::from_str(&line).map_err(|e| e.to_string())?;
        if encoded(&lean.names)? != x.names.iter().map(bytes).collect::<Vec<_>>() {
            return Err(format!("Lean has other names for {}: {line}", show(&x.names[0])));
        }
        let mut axioms = encoded(&lean.axioms)?;
        axioms.sort();
        if axioms != x.axioms.iter().map(bytes).collect::<Vec<_>>() {
            return Err(format!("Lean has other axioms for {}: {line}", show(&x.names[0])));
        }
    }
    if let Some(line) = next()? {
        return Err(format!("Lean has one more declaration: {line}"));
    }
    // It fails at its end if the kernel has a name that it did not print.
    if !child.wait().map_err(|e| e.to_string())?.success() {
        return Err("Lean refuses the export".into());
    }
    Ok(githash)
}

/// The names are unique; they include `Ax` and the names that kernels expand literals into; and
/// every declaration is safe, as Lean's kernel does not check the others again.
fn well_formed(env: &Env) -> Result<(), Error> {
    let mut all: Vec<Vec<u8>> = env.decls().iter().flat_map(|(x, _)| x.names.iter().map(bytes)).collect();
    let count = all.len();
    all.sort();
    all.dedup();
    if all.len() != count {
        return Err("two declarations have one name".into());
    }
    for n in ce::allowed_axioms().iter().chain(&ce::builtin_names()) {
        if !env.defines(n) {
            return Err(format!("no declaration of {}", show(n)));
        }
    }
    match env.decls().iter().find(|(x, _)| !ce::is_safe(&x.decl)) {
        Some((x, _)) => Err(format!("{} is not safe", show(&x.names[0]))),
        None => Ok(()),
    }
}

/// Our nanoda adds, for each nested block, exactly the names that Lean adds. (It stops this
/// program if it finds others.) Gives the number of nested blocks.
fn nested_blocks(env: &Env) -> Result<usize, Error> {
    let nested = env.decls().iter().filter(|(x, _)| matches!(&x.decl, Decl::Induct(..)) && x.names.len() > ce::names(&x.decl).len());
    let mut count = 0;
    for (x, _) in nested {
        let (items, hints) = env.context(&x.names[0]);
        assert!(items.iter().any(|i| name_eq(&i.names[0], &x.names[0])));
        margin_nanoda::accepts(&items, &[], &hints).map_err(|e| format!("{}: {e}", show(&x.names[0])))?;
        count += 1;
    }
    Ok(count)
}

/// `name` and `rev` of each package of a `lake-manifest.json`.
fn packages(manifest: &[u8]) -> Result<Value, Error> {
    let m: Value = serde_json::from_slice(manifest).map_err(|e| format!("the Lake manifest: {e}"))?;
    let all = m["packages"].as_array().ok_or("the Lake manifest has no packages")?;
    let one = |p: &Value| match (&p["type"], &p["name"], &p["rev"]) {
        (Value::String(t), Value::String(n), Value::String(r)) if t == "git" && r.len() == 40 => Ok(json!({"name": n, "rev": r})),
        _ => Err(format!("a package that is not a commit of a repository: {p}")),
    };
    all.iter().map(one).collect::<Result<Vec<_>, _>>().map(Value::Array)
}

/// `rebuild`: how to make the export again, in words.
pub fn entry(lean: &str, export: &Path, manifest: Option<&Path>, rebuild: &str) -> Result<Source, Error> {
    let file = std::fs::File::open(export).map_err(|e| format!("{}: {e}", export.display()))?;
    let (meta, decls): (Value, Vec<Exported>) = read_with_meta(BufReader::new(file))?;
    let env = Env::new(decls)?;
    well_formed(&env)?;
    eprintln!("{} declarations; Lean checks them again", env.decls().len());
    let githash = lean_agrees(lean, export, &env)?;
    if meta["lean"]["githash"] != *githash {
        return Err(format!("this Lean is {githash}, but the export is of {}", meta["lean"]));
    }
    eprintln!("Lean agrees; nanoda accepts the {} nested blocks", nested_blocks(&env)?);
    let manifest = manifest.map(std::fs::read).transpose().map_err(|e| e.to_string())?;
    let entry = json!({
        "env_root": hex(&env.root()),
        "format_version": "ce1",
        "status": "accepted",
        "lean": meta["lean"],
        // `leanexport` is a part of Lean.
        "exporter": {"name": meta["exporter"]["name"], "version": meta["exporter"]["version"], "commit": githash},
        "envbuild": {"commit": commit()?},
        "packages": manifest.as_deref().map_or(Ok(json!([])), packages)?,
        "lake_manifest": manifest.as_deref().map(|m| hex(&margin_run::sha256(m))),
        "checked_by": [format!("lean4@{githash}")],
        "rebuild": rebuild,
    });
    Ok(Source { entry, nested_blocks: vec![crate::kernel_id()] })
}

/// These need Lean 4.36.0: set `LEAN` to it, and run `cargo test --release -p margin-lists -- --ignored`.
#[cfg(test)]
mod tests {
    use super::*;
    use margin_prover::export::read;

    const DEMO: &str = include_str!("../../prover/tests/demo.ndjson");
    const TREE: &str = include_str!("../tests/tree.ndjson");

    fn lean() -> String {
        std::env::var("LEAN").expect("LEAN is the path of `lean`")
    }

    /// Lean on `lean_reads`, against what this program has of `we_read`.
    fn agree(name: &str, lean_reads: &str, we_read: Vec<Exported>) -> Result<String, Error> {
        let file = std::env::temp_dir().join(format!("margin-lists-{}-{name}.ndjson", std::process::id()));
        std::fs::write(&file, lean_reads).unwrap();
        let r = lean_agrees(&lean(), &file, &Env::new(we_read).unwrap());
        std::fs::remove_file(&file).unwrap();
        r
    }

    fn refused(name: &str, lean_reads: &str, we_read: Vec<Exported>, why: &str) {
        let e = agree(name, lean_reads, we_read).unwrap_err();
        assert!(e.contains(why), "{name}: {e}");
    }

    fn all(text: &str) -> Vec<Exported> {
        read(text.as_bytes()).unwrap()
    }

    #[test]
    #[ignore = "needs Lean"]
    fn lean_and_this_program_agree() {
        for (name, x) in [("demo", DEMO), ("tree", TREE)] {
            assert_eq!(agree(name, x, all(x)).unwrap(), "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9");
        }
    }

    #[test]
    #[ignore = "needs Lean"]
    fn what_lean_refuses() {
        // A proof of something else: the first theorem's value is its type.
        let line = DEMO.lines().find(|l| l.contains("\"thm\"")).unwrap();
        let mut v: Value = serde_json::from_str(line).unwrap();
        v["thm"]["value"] = v["thm"]["type"].clone();
        let bad = DEMO.replacen(line, &v.to_string(), 1);
        refused("proof", &bad, all(&bad), "refuses");
        // An export that does not say a recursor.
        let bad = without_recursor(DEMO, 0).unwrap();
        refused("rec", &bad, all(&bad), "other names");
        let bad = last_unsaid();
        refused("nested", &bad, all(&bad), "other names");
    }

    /// The export `x` without recursor `i` of its last block.
    fn without_recursor(x: &str, i: usize) -> Option<String> {
        let line = x.lines().rfind(|l| l.contains("\"inductive\"")).unwrap();
        let mut v: Value = serde_json::from_str(line).unwrap();
        let recs = v["inductive"]["recs"].as_array_mut().unwrap();
        (i < recs.len()).then(|| recs.remove(i))?;
        Some(x.replacen(line, &v.to_string(), 1))
    }

    /// `tree.ndjson` without `Left.rec_3`. Without one of the four others, it is not read.
    fn last_unsaid() -> String {
        let all: Vec<String> = (0..).map_while(|i| without_recursor(TREE, i)).collect();
        assert_eq!(all.len(), 5);
        let mut read: Vec<String> = all.into_iter().filter(|x| read(x.as_bytes()).is_ok()).collect();
        assert_eq!(read.len(), 1);
        read.remove(0)
    }

    #[test]
    fn nanoda_finds_the_names_of_nested_blocks() {
        assert_eq!(nested_blocks(&Env::new(all(TREE)).unwrap()), Ok(2));
        let env = Env::new(all(&last_unsaid())).unwrap();
        assert!(!std::panic::catch_unwind(|| nested_blocks(&env)).is_ok_and(|r| r.is_ok()));
    }

    /// The program has the export's declarations, but gets something wrong.
    #[test]
    #[ignore = "needs Lean"]
    fn what_this_program_gets_wrong() {
        let show_all = |x: &[Exported]| x.iter().map(|x| show(&x.names[0])).collect::<Vec<_>>();
        // `bad_claim` needs `sorryAx`: take it for a proof without axioms.
        let mut wrong = all(DEMO);
        let i = show_all(&wrong).iter().position(|n| n == "bad_claim").unwrap();
        let Decl::Thm(claim, _) = wrong[i].decl.clone() else { panic!() };
        let ty = claim.ty.clone();
        wrong[i].decl = Decl::Thm(claim, ty);
        refused("axioms", DEMO, wrong, "other axioms");
        // One declaration less, and one more.
        let mut less = all(DEMO);
        less.pop();
        refused("less", DEMO, less, "one more declaration");
        let mut twice = all(DEMO);
        twice.push(twice[0].clone());
        refused("more", DEMO, twice, "stopped before");
    }

    #[test]
    fn bad_environments() {
        let env = |x: Vec<Exported>| well_formed(&Env::new(x).unwrap()).unwrap_err();
        let mut twice = all(DEMO);
        twice.push(twice[0].clone());
        assert!(env(twice).contains("one name"));
        assert!(env(all(TREE)).contains("no declaration of"));
        // The numbers of the lines are those of a reader who counts.
        assert!(read(DEMO.replacen("{\"in\":2,", "{\"in\":7,", 1).as_bytes()).err().unwrap().contains("not number 2"));
    }

    #[test]
    fn lake_manifests() {
        let rev = "ab".repeat(20);
        let good = format!(r#"{{"packages": [{{"type": "git", "name": "x", "rev": "{rev}", "url": "u"}}]}}"#);
        assert_eq!(packages(good.as_bytes()), Ok(json!([{"name": "x", "rev": rev}])));
        assert!(packages(good.replace("git", "path").as_bytes()).is_err());
        assert!(packages(good.replace(&rev, "main").as_bytes()).is_err());
    }
}
