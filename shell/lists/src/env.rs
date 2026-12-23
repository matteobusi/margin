//! The entry of an environment, after the checks that A6 asks for (`docs/trust-lists-v2.md`,
//! "`envs.json`"). Each failure is an error: then the environment must not be listed.
use crate::{commit, hex, Source};
use margin_core::ce::{self, name_eq, Decl, Name};
use margin_core::data::Item;
use margin_nanoda::Hint;
use margin_prover::env::Indexer;
use margin_prover::export::Reader;
use margin_prover::{bytes, entry as opened, name as name_of, show, Index, It};
use serde::Deserialize;
use serde_json::{json, Value};
use std::collections::{BTreeMap, HashMap};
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

/// An environment that is read: what the checks need of each declaration.
struct All {
    reader: Reader,
    index: Indexer,
    decls: Vec<Row>,
    /// The declaration that defines a name.
    defined: HashMap<Vec<u8>, usize>,
}

struct Row {
    names: Vec<Name>,
    lines: String,
    safe: bool,
    nested: bool,
}

/// Read an export. The names are unique. (The index refuses a name that is used before its
/// declaration.)
fn read_all(input: impl BufRead) -> Result<All, Error> {
    let mut all = All { reader: Reader::default(), index: Indexer::default(), decls: vec![], defined: HashMap::new() };
    let All { reader, index, decls, defined } = &mut all;
    reader.each(input, |r, lines| {
        let x = r.declaration(lines)?;
        index.add(&x)?;
        for n in &x.names {
            if defined.insert(bytes(n), decls.len()).is_some() {
                return Err(format!("two declarations have one name: {}", show(n)));
            }
        }
        let nested = matches!(&x.decl, Decl::Induct(..)) && x.names.len() > ce::names(&x.decl).len();
        decls.push(Row { safe: ce::is_safe(&x.decl), names: x.names, lines: lines.into(), nested });
        Ok(())
    })?;
    Ok(all)
}

/// Lean's kernel accepts every declaration of the export, and for each one Lean finds the names
/// and the axioms that the index commits. Gives the commit of that Lean.
fn lean_agrees(lean: &str, export: &Path, env: &All) -> Result<String, Error> {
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
    for x in &env.decls {
        let line = next()?.ok_or_else(|| format!("Lean stopped before {}", show(&x.names[0])))?;
        let lean: Checked = serde_json::from_str(&line).map_err(|e| e.to_string())?;
        if encoded(&lean.names)? != x.names.iter().map(bytes).collect::<Vec<_>>() {
            return Err(format!("Lean has other names for {}: {line}", show(&x.names[0])));
        }
        let mut axioms = encoded(&lean.axioms)?;
        axioms.sort();
        if axioms != env.index.axioms.get(&x.names[0]).unwrap_or_default().iter().map(bytes).collect::<Vec<_>>() {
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

/// The names include `Ax` and the names that kernels expand literals into; and every declaration
/// is safe, as Lean's kernel does not check the others again.
fn well_formed(env: &All) -> Result<(), Error> {
    for n in ce::allowed_axioms().iter().chain(&ce::builtin_names()) {
        if !env.defined.contains_key(&bytes(n)) {
            return Err(format!("no declaration of {}", show(n)));
        }
    }
    match env.decls.iter().find(|x| !x.safe) {
        Some(x) => Err(format!("{} is not safe", show(&x.names[0]))),
        None => Ok(()),
    }
}

/// The declaration at `i` and all that it needs, as a run opens them, with their hints.
fn context(env: &All, i: usize) -> Result<(Vec<It>, Vec<Hint>), Error> {
    let mut found: BTreeMap<usize, (It, Option<Hint>)> = BTreeMap::new();
    let mut todo = vec![i];
    while let Some(i) = todo.pop() {
        if found.contains_key(&i) {
            continue;
        }
        let x = env.reader.declaration(&env.decls[i].lines)?;
        let decl = opened(&x.decl);
        let refs = ce::refs(&decl);
        let mut need: Vec<Name> = refs.clone();
        // nanoda makes the terms of a literal from these.
        if x.names.iter().any(|n| name_eq(n, &name_of("String"))) {
            need.extend(ce::builtin_names());
        }
        todo.extend(need.iter().filter_map(|n| env.defined.get(&bytes(n))));
        let axioms = env.index.axioms.get(&x.names[0]).unwrap_or_default().to_vec();
        found.insert(i, (Item { decl, names: x.names, axioms, refs }, x.hint));
    }
    let (items, hints): (Vec<_>, Vec<_>) = found.into_values().unzip();
    Ok((items, hints.into_iter().flatten().collect()))
}

/// Our nanoda adds, for each nested block, exactly the names that Lean adds. (It stops this
/// program if it finds others.) Gives the number of nested blocks.
fn nested_blocks(env: &All) -> Result<usize, Error> {
    let mut count = 0;
    for (i, x) in env.decls.iter().enumerate().filter(|(_, x)| x.nested) {
        let (items, hints) = context(env, i)?;
        margin_nanoda::accepts(&items, &[], &hints).map_err(|e| format!("{}: {e}", show(&x.names[0])))?;
        count += 1;
    }
    Ok(count)
}

/// `name`, `url` and `rev` of each package of a `lake-manifest.json`.
fn packages(manifest: &[u8]) -> Result<Vec<Value>, Error> {
    let m: Value = serde_json::from_slice(manifest).map_err(|e| format!("the Lake manifest: {e}"))?;
    let all = m["packages"].as_array().ok_or("the Lake manifest has no packages")?;
    let one = |p: &Value| match (&p["type"], &p["name"], &p["url"], &p["rev"]) {
        (Value::String(t), Value::String(n), Value::String(u), Value::String(r)) if t == "git" && r.len() == 40 => {
            Ok(json!({"name": n, "url": u, "rev": r}))
        }
        _ => Err(format!("a package that is not a commit of a repository: {p}")),
    };
    all.iter().map(one).collect()
}

/// The package whose module is the environment, and its `lake-manifest.json`, which names all
/// others.
pub struct Package {
    pub name: String,
    pub url: String,
    pub rev: String,
    pub manifest: Vec<u8>,
}

/// The entry, and the index for those who prove over it. `rebuild`: how to make the export again.
pub fn entry(lean: &str, export: &Path, package: Option<&Package>, rebuild: &str) -> Result<(Source, Index), Error> {
    let file = std::fs::File::open(export).map_err(|e| format!("{}: {e}", export.display()))?;
    let mut env = read_all(BufReader::new(file))?;
    well_formed(&env)?;
    eprintln!("{} declarations; nanoda checks the nested blocks", env.decls.len());
    eprintln!("nanoda accepts the {} nested blocks; Lean checks all again", nested_blocks(&env)?);
    // Lean needs as much memory as the expressions here, which no step after this one reads.
    let meta = std::mem::take(&mut env.reader).meta;
    let githash = lean_agrees(lean, export, &env)?;
    if meta["lean"]["githash"] != *githash {
        return Err(format!("this Lean is {githash}, but the export is of {}", meta["lean"]));
    }
    eprintln!("Lean agrees");
    let index = env.index.finish();
    let mut all = Vec::new();
    if let Some(p) = package {
        all.push(json!({"name": p.name, "url": p.url, "rev": p.rev}));
        all.extend(packages(&p.manifest)?);
    }
    let entry = json!({
        "env_root": hex(&index.root()),
        "format_version": "ce1",
        "status": "accepted",
        "lean": meta["lean"],
        // `leanexport` is a part of Lean.
        "exporter": {"name": meta["exporter"]["name"], "version": meta["exporter"]["version"], "commit": githash},
        "envbuild": {"commit": commit()?},
        "packages": all,
        "lake_manifest": package.map(|p| hex(&margin_run::sha256(&p.manifest))),
        "checked_by": [format!("lean4@{githash}")],
        "rebuild": rebuild,
    });
    Ok((Source { entry, nested_blocks: vec![crate::kernel_id()] }, index))
}

/// These need Lean 4.36.0: set `LEAN` to it, and run `cargo test --release -p margin-lists -- --ignored`.
#[cfg(test)]
mod tests {
    use super::*;

    const DEMO: &str = include_str!("../../prover/tests/demo.ndjson");
    const TREE: &str = include_str!("../tests/tree.ndjson");

    fn lean() -> String {
        std::env::var("LEAN").expect("LEAN is the path of `lean`")
    }

    fn all(text: &str) -> All {
        read_all(text.as_bytes()).unwrap()
    }

    fn error(text: &str) -> Error {
        read_all(text.as_bytes()).err().unwrap()
    }

    /// Lean on `lean_reads`, against what this program has of `we_read`.
    fn agree(name: &str, lean_reads: &str, we_read: &str) -> Result<String, Error> {
        let file = std::env::temp_dir().join(format!("margin-lists-{}-{name}.ndjson", std::process::id()));
        std::fs::write(&file, lean_reads).unwrap();
        let r = lean_agrees(&lean(), &file, &all(we_read));
        std::fs::remove_file(&file).unwrap();
        r
    }

    fn refused(name: &str, lean_reads: &str, we_read: &str, why: &str) {
        let e = agree(name, lean_reads, we_read).unwrap_err();
        assert!(e.contains(why), "{name}: {e}");
    }

    #[test]
    #[ignore = "needs Lean"]
    fn lean_and_this_program_agree() {
        for (name, x) in [("demo", DEMO), ("tree", TREE)] {
            assert_eq!(agree(name, x, x).unwrap(), "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9");
        }
    }

    /// `DEMO`, with the value of its theorem `i` replaced by its type.
    fn other_value(i: usize) -> String {
        let line = DEMO.lines().filter(|l| l.starts_with("{\"thm\"")).nth(i).unwrap();
        let mut v: Value = serde_json::from_str(line).unwrap();
        v["thm"]["value"] = v["thm"]["type"].clone();
        DEMO.replacen(line, &v.to_string(), 1)
    }

    #[test]
    #[ignore = "needs Lean"]
    fn what_lean_refuses() {
        // A proof of something else.
        let bad = other_value(0);
        refused("proof", &bad, &bad, "refuses");
        // An export that does not say a recursor.
        let bad = without_recursor(DEMO, 0).unwrap();
        refused("rec", &bad, &bad, "other names");
        let bad = last_unsaid();
        refused("nested", &bad, &bad, "other names");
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
        let mut read: Vec<String> = all.into_iter().filter(|x| read_all(x.as_bytes()).is_ok()).collect();
        assert_eq!(read.len(), 1);
        read.remove(0)
    }

    #[test]
    fn nanoda_finds_the_names_of_nested_blocks() {
        assert_eq!(nested_blocks(&all(TREE)), Ok(2));
        let env = std::panic::AssertUnwindSafe(all(&last_unsaid()));
        assert!(!std::panic::catch_unwind(|| nested_blocks(&env)).is_ok_and(|r| r.is_ok()));
    }

    /// The program has the export's declarations, but gets something wrong.
    #[test]
    #[ignore = "needs Lean"]
    fn what_this_program_gets_wrong() {
        // `bad_claim` needs `sorryAx`: take it for a proof without axioms.
        let bad = all(DEMO).decls.iter().filter(|x| x.lines.starts_with("{\"thm\"")).position(|x| show(&x.names[0]) == "bad_claim");
        refused("axioms", DEMO, &other_value(bad.unwrap()), "other axioms");
        // One declaration less, and one more.
        let less = DEMO.trim_end().rsplit_once('\n').unwrap().0;
        refused("less", DEMO, less, "one more declaration");
        refused("more", less, DEMO, "stopped before");
    }

    #[test]
    fn bad_environments() {
        let last = DEMO.trim_end().lines().last().unwrap();
        assert!(error(&format!("{DEMO}\n{last}")).contains("one name"));
        assert!(well_formed(&all(TREE)).unwrap_err().contains("no declaration of"));
        // The numbers of the lines are those of a reader who counts.
        assert!(error(&DEMO.replacen("{\"in\":2,", "{\"in\":7,", 1)).contains("not number 2"));
        // A declaration that comes before one that it mentions.
        let first = DEMO.lines().find(|l| l.starts_with("{\"inductive\"")).unwrap();
        assert!(error(&DEMO.replacen(first, "", 1)).contains("that nothing defines"));
    }

    #[test]
    fn lake_manifests() {
        let rev = "ab".repeat(20);
        let good = format!(r#"{{"packages": [{{"type": "git", "name": "x", "rev": "{rev}", "url": "u"}}]}}"#);
        assert_eq!(packages(good.as_bytes()), Ok(vec![json!({"name": "x", "url": "u", "rev": rev})]));
        assert!(packages(good.replace("git", "path").as_bytes()).is_err());
        assert!(packages(good.replace(&rev, "main").as_bytes()).is_err());
    }
}
