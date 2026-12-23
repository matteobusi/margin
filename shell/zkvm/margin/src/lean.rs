//! `margin show`: an accepted receipt as a person writes Lean. The reader's own Lean writes the terms
//! (`Show.lean`), over the environment that the receipt names; this file gives it the published
//! declarations, and puts its texts where `margin verify` writes terms in full.
//!
//! **Lean gets other names**: a published name gets its mark and number, `Good†2`, so that no text
//! shows it without them, and so that it is none of the environment's.
use margin_core::ce::{Decl, Expr, Hints, Level, Literal, Name, Node};
use margin_verifier::check::PINNED;
use margin_verifier::show::{bytes, component, name, numbers, shown_with, terms, Shown, Texts};
use margin_verifier::Leaf;
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::path::Path;
use std::process::Command;

type Error = String;

const SHOW: &str = include_str!("Show.lean");

pub const LEGEND: &str = "Names with † are the owner's: compare their numbers, as names can look alike. Terms leave out their namespaces. All others are the environment's.
Your Lean wrote the terms, and read each text back as the same term. Those that did not pass are in full, as in `margin verify`.
x0, x1, … are bound variables: a receipt does not have their names.";

/// Larger terms are written in full: as Lean writes no part once, they would be too long.
const NODES: u64 = 4000;
const HEIGHT: u32 = 200;

/// Commits whose environment is that of the entry of another commit: Lean 4.37.0 (its kernel and `Init` are those of
/// 4.37.1), and the Mathlib of each (they differ in the file that names Lean's version).
const SAME: [(&str, &str); 2] = [
    ("6be762c4573d467cf3159beda61a8e74cc269a36", "8ace68f13a4e75a6379035dc8cb6366221ca8c1d"),
    ("58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf", "b19a33db3379b26e9dd8e640ee93c4f0548fca0a"),
];

/// `commit`, and those that serve as well.
fn serve(commit: &str) -> impl Iterator<Item = &str> {
    [commit].into_iter().chain(SAME.iter().filter(move |(c, _)| *c == commit).map(|(_, same)| *same))
}

/// The environment of a receipt, as its entry names it.
pub struct Environment {
    githash: String,
    version: String,
    module: String,
    /// Name and commit.
    packages: Vec<(String, String)>,
}

/// The entry of this release with this root.
pub fn environment(root: &str) -> Result<Environment, Error> {
    let all: Value = serde_json::from_slice(PINNED).map_err(|e| e.to_string())?;
    let envs = all["envs"].as_array().ok_or("no environments")?;
    let e = envs.iter().find(|e| e["env_root"] == root).ok_or("no entry for the environment")?;
    let str = |v: &Value| v.as_str().map(String::from).ok_or("the entry of the environment is not complete");
    // `leanexport MODULE`, or `margin-lists pin … --module MODULE …`.
    let rebuild = str(&e["rebuild"])?;
    let mut words = rebuild.split(' ').skip_while(|w| !["leanexport", "--module"].contains(w));
    let packages = e["packages"].as_array().into_iter().flatten();
    Ok(Environment {
        githash: str(&e["lean"]["githash"])?,
        version: str(&e["lean"]["version"])?,
        module: words.nth(1).ok_or("the entry does not name a module")?.into(),
        packages: packages.map(|p| Ok((str(&p["name"])?, str(&p["rev"])?))).collect::<Result<_, Error>>()?,
    })
}

impl Environment {
    /// Lean, with the environment's modules where it finds them.
    fn lean(&self, project: Option<&Path>) -> Result<Command, Error> {
        let Some(project) = project else {
            if !self.packages.is_empty() {
                return Err(format!("the environment has packages: give a Lake project that has them, with --project\n{}", self.words()));
            }
            let mut c = Command::new("lean");
            c.arg(format!("+leanprover/lean4:v{}", self.version)).env_remove("LEAN_PATH");
            return Ok(c);
        };
        let manifest = project.join("lake-manifest.json");
        let all = std::fs::read(&manifest).map_err(|e| format!("{}: {e}", manifest.display()))?;
        let all: Value = serde_json::from_slice(&all).map_err(|e| format!("{}: {e}", manifest.display()))?;
        for (name, rev) in &self.packages {
            let has = |p: &Value| p["name"] == name.as_str() && serve(rev).any(|r| p["rev"] == r);
            if !all["packages"].as_array().is_some_and(|l| l.iter().any(has)) {
                return Err(format!("{} does not have {name} at {rev}\n{}", project.display(), self.words()));
            }
        }
        let mut c = Command::new("lake");
        c.args(["env", "lean"]).current_dir(project);
        Ok(c)
    }

    fn words(&self) -> String {
        let packages: Vec<_> = self.packages.iter().map(|(n, r)| format!("  {n} at {r}")).collect();
        format!("the environment: {} of Lean {}, with\n{}", self.module, self.version, packages.join("\n"))
    }
}

/// The names that Lean gets for the published ones.
struct Names {
    given: BTreeMap<Vec<u8>, Value>,
    /// How Lean writes each, and how `margin verify` does.
    written: BTreeMap<String, String>,
}

fn exact(s: &[u8]) -> Result<&str, Error> {
    std::str::from_utf8(s).map_err(|_| "a name that is not UTF-8".into())
}

fn parts(n: &Name) -> Result<Vec<Value>, Error> {
    Ok(match n {
        Name::Anonymous => vec![],
        Name::Str(p, s) => [parts(p)?, vec![exact(s)?.into()]].concat(),
        Name::Num(p, i) => [parts(p)?, vec![(*i).into()]].concat(),
    })
}

/// An escaped name as one part: Lean gives some parts of names a meaning.
fn flat(n: String) -> String {
    n.replace(['«', '»'], "")
}

/// How terms mention a published name, whose number tells which one it is: without its namespace, but
/// with the names before it that are published too, as in `Bundle.mk`.
fn short(n: &Name, published: impl Fn(&Name) -> bool + Copy) -> String {
    let (p, last) = match n {
        Name::Anonymous => return name(n),
        Name::Str(p, s) => (p, component(s)),
        Name::Num(p, i) => (p, i.to_string()),
    };
    let named = |p: &Name| if let Name::Anonymous = p { false } else { published(p) };
    if named(p) { format!("{}.{last}", short(p, published)) } else { last }
}

impl Names {
    fn new(leaves: &[Leaf]) -> Result<Self, Error> {
        let numbers = numbers(leaves);
        let short = |n: &Name| short(n, |p| numbers.contains_key(&bytes(p)));
        let number = |n: &Name| numbers.get(&bytes(n)).ok_or("a name without a number");
        let mut x = Names { given: BTreeMap::new(), written: BTreeMap::new() };
        for leaf in leaves {
            let types = if let Decl::Induct(_, _, types, _) = &leaf.decl { &types[..] } else { &[] };
            let ours = if types.is_empty() { leaf.names.len() } else { types.iter().map(|t| 1 + t.ctors.len()).sum() };
            for (k, n) in leaf.names.iter().enumerate() {
                let (parts, lean) = if k < ours {
                    let one = format!("{}†{}", flat(short(n)), number(n)?);
                    (vec![one.clone()], format!("«{one}»"))
                } else {
                    // The kernel names them: `rec` of each type; then, of the first one, `rec_1`, … for
                    // nested types.
                    let (of, rec) = match k - ours {
                        j if j < types.len() => (j, "rec".to_string()),
                        j => (0, format!("rec_{}", j - types.len() + 1)),
                    };
                    let of = &types.get(of).ok_or("a name too many")?.name;
                    let of = format!("{}†{}", flat(short(of)), number(of)?);
                    (vec![of.clone(), rec.clone()], format!("«{of}».{rec}"))
                };
                x.given.insert(bytes(n), parts.into());
                x.written.insert(lean, format!("{}†{}", short(n), number(n)?));
            }
        }
        Ok(x)
    }

    fn name(&self, n: &Name) -> Result<Value, Error> {
        match self.given.get(&bytes(n)) {
            Some(v) => Ok(v.clone()),
            None => Ok(parts(n)?.into()),
        }
    }

    fn level(&self, l: &Level) -> Value {
        match l {
            Level::Zero => 0.into(),
            Level::Succ(a) => json!(["succ", self.level(a)]),
            Level::Max(a, b) => json!(["max", self.level(a), self.level(b)]),
            Level::IMax(a, b) => json!(["imax", self.level(a), self.level(b)]),
            Level::Param(n) => json!(["param", universe(n)]),
        }
    }

    fn term(&self, e: &Expr) -> Result<Value, Error> {
        let node = |n: &Node| {
            Ok(match n {
                Node::BVar(i) => json!(["var", i]),
                Node::Sort(l) => json!(["sort", self.level(l)]),
                Node::Const(n, us) => json!(["const", self.name(n)?, us.iter().map(|u| self.level(u)).collect::<Vec<_>>()]),
                Node::App(f, a) => json!(["app", f, a]),
                Node::Lam(t, b) => json!(["fun", t, b]),
                Node::Forall(t, b) => json!(["all", t, b]),
                Node::Let(t, v, b, have) => json!(["let", t, v, b, have]),
                Node::Lit(Literal::Nat(d)) => json!(["nat", d]),
                Node::Lit(Literal::Str(s)) => json!(["str", exact(s)?]),
                Node::Proj(s, i, x) => json!(["proj", self.name(s)?, i, x]),
            })
        };
        e.nodes.iter().map(node).collect::<Result<Vec<_>, Error>>().map(Value::from)
    }

    fn decl(&self, id: usize, d: &Decl) -> Result<Value, Error> {
        let of = |kind: &str, c: &margin_core::ce::ConstVal| -> Result<Value, Error> {
            let lparams: Vec<_> = c.lparams.iter().map(universe).collect();
            Ok(json!({"kind": kind, "name": self.name(&c.name)?, "lparams": lparams, "type": self.term(&c.ty)?}))
        };
        let mut v = match d {
            Decl::Stmt(_, c) => of("theorem", c)?,
            Decl::Defn(c, ..) => of("def", c)?,
            Decl::Opaque(c, ..) => of("opaque", c)?,
            Decl::Induct(us, params, types, _) => {
                let mut all = Vec::new();
                for t in types {
                    let ctor = |c: &margin_core::ce::Ctor| Ok(json!({"name": self.name(&c.name)?, "type": self.term(&c.ty)?}));
                    let ctors = t.ctors.iter().map(ctor).collect::<Result<Vec<_>, Error>>()?;
                    all.push(json!({"name": self.name(&t.name)?, "type": self.term(&t.ty)?, "ctors": ctors}));
                }
                json!({"kind": "inductive", "lparams": us.iter().map(universe).collect::<Vec<_>>(), "params": params, "types": all})
            }
            Decl::Axiom(..) | Decl::Thm(..) | Decl::Quot => return Err("a declaration that no receipt publishes".into()),
        };
        if let Decl::Defn(_, x, ..) | Decl::Opaque(_, x, _) = d {
            v["value"] = self.term(x)?;
        }
        if let Decl::Defn(_, _, h, _) = d {
            v["hints"] = match h {
                Hints::Opaque => "opaque".into(),
                Hints::Abbrev => "abbrev".into(),
                Hints::Regular(n) => (*n).into(),
            };
        }
        v["id"] = id.into();
        v["small"] = terms(d).into_iter().map(small).collect::<Vec<_>>().into();
        Ok(v)
    }

    /// What Lean wrote, with the names as `margin verify` writes them.
    fn shown(&self, s: &str) -> Result<String, Error> {
        let mut out = String::new();
        let mut rest = s;
        while let Some(at) = rest.find('«') {
            out += &rest[..at];
            rest = &rest[at..];
            let end = rest.find('»').ok_or("Lean wrote half a name")? + '»'.len_utf8();
            let rec = rest[end..].strip_prefix(".rec").map_or(0, |r| {
                ".rec".len() + r.find(|c: char| c != '_' && !c.is_ascii_digit()).unwrap_or(r.len())
            });
            // The name of a recursor, or else that of a type.
            let (n, len) = match (self.written.get(&rest[..end + rec]), self.written.get(&rest[..end])) {
                (Some(n), _) => (n.as_str(), end + rec),
                (None, Some(n)) => (n.as_str(), end),
                // A name of the environment.
                (None, None) => (&rest[..end], end),
            };
            out += n;
            rest = &rest[len..];
        }
        Ok(out + rest)
    }
}

fn universe(n: &Name) -> Value {
    vec![flat(name(n))].into()
}

/// Whether Lean is asked to write `e`: it is not large, and its text (strings) is plain, so that it
/// cannot hide what comes next, or look like a mark.
fn small(e: &Expr) -> bool {
    let (mut size, mut height) = (Vec::<u64>::new(), Vec::<u32>::new());
    for n in &e.nodes {
        let children = match n {
            Node::App(a, b) | Node::Lam(a, b) | Node::Forall(a, b) => vec![*a, *b],
            Node::Let(a, b, c, _) => vec![*a, *b, *c],
            Node::Proj(_, _, a) => vec![*a],
            Node::Lit(Literal::Str(s)) if !s.iter().all(|c| (b' '..=b'~').contains(c)) => return false,
            _ => vec![],
        };
        // `decl_ok`: a child is an earlier node.
        size.push(children.iter().fold(1, |s, c| s.saturating_add(size[*c as usize])));
        height.push(children.iter().map(|c| height[*c as usize] + 1).max().unwrap_or(0));
    }
    size.last().is_some_and(|s| *s <= NODES) && height.last().is_some_and(|h| *h <= HEIGHT)
}

/// The places of `leaves`, each after those that it mentions.
fn sorted(leaves: &[Leaf]) -> Vec<usize> {
    let mut defines = BTreeMap::new();
    for (i, x) in leaves.iter().enumerate() {
        defines.extend(x.names.iter().map(|n| (bytes(n), i)));
    }
    let mut seen = vec![false; leaves.len()];
    let mut out = Vec::new();
    // A place, and whether what it mentions is there already.
    let mut todo: Vec<(usize, bool)> = (0..leaves.len()).rev().map(|i| (i, false)).collect();
    while let Some((i, ready)) = todo.pop() {
        if ready {
            out.push(i);
        } else if !std::mem::replace(&mut seen[i], true) {
            todo.push((i, true));
            todo.extend(leaves[i].refs.iter().filter_map(|n| defines.get(&bytes(n))).map(|j| (*j, false)));
        }
    }
    out
}

/// How the terms are written.
#[derive(Default)]
pub struct Count {
    /// Read back by Lean as the same term: with usual notation, or with all arguments.
    pub short: usize,
    pub explicit: usize,
    /// In full, as `margin verify` does.
    pub full: usize,
}

/// What a reader sees of `leaves`, as Lean writes it. `dir`: an empty directory for this.
pub fn show(leaves: &[Leaf], env: &Environment, project: Option<&Path>, dir: &Path) -> Result<(Shown, Count), Error> {
    let names = Names::new(leaves)?;
    let decls = sorted(leaves).into_iter().map(|i| names.decl(i, &leaves[i].decl)).collect::<Result<Vec<_>, _>>()?;
    let (script, input, output) = (dir.join("Show.lean"), dir.join("in.json"), dir.join("out.json"));
    let at = |e: std::io::Error| format!("{}: {e}", dir.display());
    std::fs::write(&script, SHOW).map_err(at)?;
    std::fs::write(&input, Value::from(decls).to_string()).map_err(at)?;
    let mut lean = env.lean(project)?;
    lean.arg("--run").args([&script, &input, &output]).args([&serve(&env.githash).collect::<Vec<_>>().join(","), &env.module]);
    if !lean.status().map_err(|e| format!("lean: {e}"))?.success() {
        return Err("Lean did not show the declarations".into());
    }
    let out: Vec<Value> = serde_json::from_slice(&std::fs::read(&output).map_err(at)?).map_err(|e| e.to_string())?;
    let (mut texts, mut count) = (Texts::new(), Count::default());
    for x in &out {
        let leaf = x["id"].as_u64().and_then(|i| leaves.get(i as usize)).ok_or("Lean gave another declaration")?;
        for (e, t) in terms(&leaf.decl).into_iter().zip(x["texts"].as_array().ok_or("Lean gave no texts")?) {
            match (t[0].as_str(), t[1].as_bool()) {
                (Some(s), Some(usual)) => {
                    texts.insert(e, names.shown(s)?);
                    *(if usual { &mut count.short } else { &mut count.explicit }) += 1;
                }
                _ => count.full += 1,
            }
        }
    }
    Ok((shown_with(leaves, &texts), count))
}

#[cfg(test)]
mod tests {
    use super::*;
    use margin_prover::export::{lean_export, read};
    use margin_verifier::show::Entry;

    fn dir(name: &str) -> std::path::PathBuf {
        let dir = std::env::temp_dir().join(format!("margin-{name}-{}", std::process::id()));
        std::fs::create_dir(&dir).unwrap();
        dir
    }

    /// The declarations of `tests/Hostile.lean`, as a receipt would publish them, and as they are shown.
    #[test]
    #[ignore = "needs Lean 4.36.0, or the version in MARGIN_TEST_LEAN"]
    fn notation_does_not_mislead() {
        let version = std::env::var("MARGIN_TEST_LEAN").unwrap_or("4.36.0".into());
        let all: Value = serde_json::from_slice(PINNED).unwrap();
        let mut envs = all["envs"].as_array().unwrap().iter();
        let entry = envs.find(|e| e["lean"]["version"] == version.as_str() && e["packages"] == json!([])).unwrap();
        let env = environment(entry["env_root"].as_str().unwrap()).unwrap();
        let dir = dir("hostile");
        let lean = |args: &[&str]| {
            let out = env.lean(None).unwrap().args(args).current_dir(&dir).output().unwrap();
            assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stdout));
            String::from_utf8(out.stdout).unwrap().trim().to_string()
        };
        std::fs::write(dir.join("Hostile.lean"), include_str!("../tests/Hostile.lean")).unwrap();
        lean(&["-o", "Hostile.olean", "Hostile.lean"]);
        let bin = Path::new(&lean(&["--print-prefix"])).join("bin/lean");
        let file = dir.join("out.ndjson");
        let claims = include_str!("../tests/Hostile.lean").lines().filter_map(|l| l.split_once("theorem "));
        let claims: Vec<_> = claims.map(|(_, l)| format!("Own.{}", l.split(' ').next().unwrap())).collect();
        let args: Vec<&str> = ["Hostile", "--"].into_iter().chain(claims.iter().map(|n| n.as_str())).collect();
        lean_export(&bin, dir.to_str(), &args, &file).unwrap();
        let all = read(std::io::BufReader::new(std::fs::File::open(&file).unwrap())).unwrap();
        let ours = |x: &margin_prover::export::Exported| name(&x.names[0]).starts_with("Own.");
        let leaves: Vec<Leaf> = all.into_iter().filter(ours).map(|x| Leaf {
            decl: margin_prover::entry(&x.decl),
            refs: margin_core::ce::refs(&x.decl),
            names: x.names,
            axioms: vec![],
        }).collect();
        let (shown, _) = show(&leaves, &env, None, &dir).unwrap();
        // Lean's kernel checks what is published: here a number that is a statement.
        let mut wrong = leaves.clone();
        let a = wrong.iter_mut().find(|x| name(&x.names[0]) == "Own.a").unwrap();
        if let Decl::Defn(_, v, ..) = &mut a.decl { v.nodes = vec![Node::Sort(Level::Zero)] }
        assert!(show(&wrong, &env, None, &dir).is_err());
        std::fs::remove_dir_all(&dir).unwrap();

        let all: Vec<&Entry> = [&shown.claims, &shown.meaning, &shown.proofs, &shown.decisions, &shown.theirs].into_iter().flatten().collect();
        let number = |n: &str| all.iter().find(|x| x.name.starts_with(&format!("{n}†"))).unwrap_or_else(|| panic!("{n}")).numbers[0];
        let of = |n: &str| &all.iter().find(|x| x.numbers[0] == number(n)).unwrap().text;
        let has = |n: &str, what: &str| assert!(of(n).contains(what), "{what}: {}", of(n));

        has("Own.plain", "∀ (x0 x1 : Nat), x0 + x1 = x1 + x0");
        has("Own.sum", &format!("evil†{}", number("Own.evil")));
        assert!(!of("Own.sum").contains("2 + 2"));
        assert!(!of("Own.inlineSum").contains("3 + 3"));
        has("Own.inlineSum", "mul");
        assert!(!of("Own.numeral").contains("5 = "));
        has("Own.types", "Int");
        has("Own.absurd", &format!("False†{}", number("Own.False")));
        has("Own.letters", &format!("a†{} + 1 = а†{}", number("Own.a"), number("Own.а")));
        has("Own.strings", "\\u{202e}abc");
        assert!(all.iter().all(|x| !x.text.contains('\u{202e}')));
        // A recursor for a nested type is written in full.
        has("Own.forest", "(Own.Tree.rec_1†");
        has("Own.size", "Tree.rec†");
        has("Own.sizes", "= 1");
    }
}
