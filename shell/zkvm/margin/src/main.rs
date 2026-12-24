//! `margin`: from a Lean project to a receipt that shows the statements of some of its theorems,
//! and hides the rest. Nothing here is trusted: a wrong run is one that the guest refuses. But it
//! handles secrets, the owner's key and the hidden proofs: see `Files`.
mod lean;

use margin_core::ce::{allowed_axioms, builtin_names, name_eq, Name};
use margin_prover::export::{lean_export, read, Exported};
use margin_prover::env::Indexer;
use margin_prover::{build, show, Env, Index, Job};
use margin_verifier::{file, show as shown, Published};
use std::io::{BufReader, Read, Write};
use std::os::unix::fs::{DirBuilderExt, OpenOptionsExt};
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode, Stdio};

const USAGE: &str = "usage:
  margin key NEW-FILE
  margin prove MODULE[,MODULE...] NAME... --guest GUEST --key FILE --out NEW-DIR
               [--project DIR] [--env INDEX] [--note TEXT] [--prepare]
  margin prove MODULE[,MODULE...] --all   (with the same options)
  margin prove-input GUEST INPUT PROOF
  margin pack PROOF PUBLISHED FILE.margin
  margin image GUEST
  margin verify FILE.margin [--full]
  margin show FILE.margin [--full] [--project DIR]

`key` makes an owner's key. `verify` checks a receipt with
the programs and environments that this release names. `show` does the same, and has your Lean write
the statements as usual in Lean; if the environment has packages, --project is a Lake project that has
them. `image` gives
the image ID of a guest. `prove` builds each MODULE of the Lake project DIR (default: here), and
proves that the theorems NAME hold, in one receipt; with --all, all theorems of these modules but the
private ones. They hold over an environment: --env is the index that `margin-lists` makes of it
(default: that of Lean's Init, made here). The receipt is
NEW-DIR/receipt.margin: publish only this file. --prepare stops before the proof, to make it on another
machine, or here with `prove-input`; then `pack` makes the receipt.";

type Error = String;

fn at<T>(path: &Path, r: std::io::Result<T>) -> Result<T, Error> {
    r.map_err(|e| format!("{}: {e}", path.display()))
}

/// Write a new file that only its owner reads.
fn write_secret(path: &Path, b: &[u8]) -> Result<(), Error> {
    let f = std::fs::OpenOptions::new().write(true).create_new(true).mode(0o600).open(path);
    at(path, f.and_then(|mut f| f.write_all(b)))
}

fn random() -> Result<[u8; 32], Error> {
    let (path, mut b) = (Path::new("/dev/urandom"), [0; 32]);
    at(path, std::fs::File::open(path).and_then(|mut f| f.read_exact(&mut b)))?;
    Ok(b)
}

fn hex(b: &[u8]) -> String {
    b.iter().map(|b| format!("{b:02x}")).collect()
}

/// The key in a file that `margin key` made. The errors never show a part of it.
fn read_key(path: &Path) -> Result<[u8; 32], Error> {
    let s = at(path, std::fs::read_to_string(path))?;
    let s = s.trim();
    if s.len() != 64 || !s.bytes().all(|c| c.is_ascii_hexdigit()) {
        return Err(format!("{}: not a key of `margin key`", path.display()));
    }
    Ok(std::array::from_fn(|i| u8::from_str_radix(&s[2 * i..][..2], 16).expect("two digits")))
}

/// Run a `lake` command in the project: what it prints.
fn lake(project: &Path, args: &[&str]) -> Result<String, Error> {
    let out = Command::new("lake").args(args).current_dir(project).stderr(Stdio::inherit()).output();
    let out = out.map_err(|e| format!("lake: {e}"))?;
    let text = String::from_utf8_lossy(&out.stdout).trim().to_string();
    if out.status.success() { Ok(text) } else { Err(format!("lake {}: {}\n{text}", args.join(" "), out.status)) }
}

/// Lists the theorems of modules.
const THEOREMS: &str = include_str!("Theorems.lean");

struct Options<'a> {
    modules: Vec<&'a str>,
    /// None: all theorems of the modules.
    names: Option<Vec<&'a str>>,
    guest: &'a Path,
    key: &'a Path,
    out: &'a Path,
    project: &'a Path,
    env: Option<&'a Path>,
    note: &'a str,
    prepare: bool,
}

/// `private/` holds the proofs; only the receipt is for others.
struct Files {
    private: PathBuf,
    receipt: PathBuf,
}

/// The theorems to show: each name as Lean reads it, and as `show` writes it.
fn theorems(x: &Options, files: &Files) -> Result<Vec<(String, String)>, Error> {
    if let Some(names) = &x.names {
        return Ok(names.iter().map(|n| (n.to_string(), n.replace(['«', '»'], ""))).collect());
    }
    let script = files.private.join("Theorems.lean");
    at(&script, std::fs::write(&script, THEOREMS))?;
    let path = at(&script, script.canonicalize())?;
    let all = lake(x.project, &[&["env", "lean", "--run", &path.to_string_lossy()], &x.modules[..]].concat())?;
    at(&script, std::fs::remove_file(&script))?;
    let all: Vec<_> = all.lines().filter_map(|l| l.split_once('\t')).map(|(a, b)| (a.into(), b.into())).collect();
    if all.is_empty() {
        return Err(format!("{} has no theorem", x.modules.join(", ")));
    }
    Ok(all)
}

/// The declarations of the project that the theorems need, their environment, and the theorems.
fn declarations(x: &Options, files: &Files) -> Result<(Vec<Exported>, Env, Vec<Name>), Error> {
    eprintln!("building {}", x.modules.join(", "));
    lake(x.project, &[&["build"], &x.modules[..]].concat())?;
    let lean = PathBuf::from(lake(x.project, &["env", "printenv", "LEAN_SYSROOT"])?).join("bin/lean");
    let lean_path = lake(x.project, &["env", "printenv", "LEAN_PATH"])?;
    let export = |file: &str, lean_path, args: &[&str]| {
        let path = files.private.join(file);
        lean_export(&lean, lean_path, args, &path)?;
        let all = read(BufReader::new(at(&path, std::fs::File::open(&path))?));
        at(&path, std::fs::remove_file(&path))?;
        all
    };
    let wanted = theorems(x, files)?;
    // A run opens the names that kernels make literals from, also if no theorem mentions them.
    let builtin: Vec<String> = builtin_names().iter().map(show).collect();
    let names = wanted.iter().map(|n| n.0.as_str()).chain(builtin.iter().map(|n| n.as_str()));
    let args: Vec<&str> = x.modules.iter().copied().chain(["--"]).chain(names).collect();
    // The module first: a wrong name then shows at once.
    let all = export("module.ndjson", Some(&lean_path), &args)?;
    if let Some((_, n)) = wanted.iter().find(|n| !all.iter().flat_map(|x| &x.names).any(|m| show(m) == n.1)) {
        return Err(format!("{} has no {n}", x.modules.join(", ")));
    }
    let index = match x.env {
        Some(f) => Index::from_bytes(&at(f, std::fs::read(f))?).map_err(|e| format!("{}: {e}", f.display()))?,
        None => {
            eprintln!("reading the environment, Init");
            let mut index = Indexer::default();
            for x in export("env.ndjson", None, &["Init"])? {
                index.add(&x)?;
            }
            index.finish()
        }
    };
    println!("The environment's root: {}", hex(&index.root()));
    if lean::environment(&hex(&index.root())).is_err() {
        eprintln!("WARNING: this release does not list this environment: its `margin verify` will refuse the receipt");
    }
    let (env, own) = Env::split(index, all)?;
    let find = |(_, n): &(String, String)| match own.iter().flat_map(|x| &x.names).find(|m| show(m) == *n) {
        Some(m) => Ok(m.clone()),
        None => Err(format!("{n} is of the environment: there is nothing to prove")),
    };
    let names = wanted.iter().map(find).collect::<Result<_, _>>()?;
    Ok((own, env, names))
}

fn prove(x: &Options) -> Result<(), Error> {
    let secret = read_key(x.key)?;
    let guest = at(x.guest, std::fs::read(x.guest))?;
    let image = risc0_binfmt::compute_image_id(&guest).map_err(|e| format!("{}: {e}", x.guest.display()))?;
    at(x.out, std::fs::DirBuilder::new().mode(0o700).create(x.out))?;
    let files = Files { private: x.out.join("private"), receipt: x.out.join("receipt.margin") };
    at(&files.private, std::fs::create_dir(&files.private))?;
    let (own, env, exports) = declarations(x, &files)?;
    let module = x.modules.join(", ");
    let mine: Vec<String> = own.iter().map(|x| show(&x.names[0])).collect();
    let run = build(Job {
        image: image.into(),
        env: &env,
        own,
        deps: &[],
        exports,
        secret: &secret,
        module: &module,
        note: x.note,
        public: true,
        salt: random()?,
    })?;
    let run = run.run;
    // The guest refuses other axioms, but does not say which.
    for l in &run.input.items[run.input.env_proofs.len()..] {
        if let Some(a) = l.axioms.iter().find(|a| !allowed_axioms().iter().any(|b| name_eq(a, b))) {
            return Err(format!("{} uses {}, an axiom that Margin does not allow", show(&l.names[0]), show(a)));
        }
    }

    // What a reader will see.
    let leaves = run.input.iface.iter().map(|p| run.input.items[*p].clone()).collect();
    let published = Published { journal: run.journal.clone(), leaves };
    println!("Everybody will see this, the module's name (\"{}\"), and the note (\"{}\"):\n", module, x.note);
    println!("{}", shown::leaves(&published.leaves));
    let seen = |n: &String| published.leaves.iter().any(|l| show(&l.names[0]) == *n);
    let hidden: Vec<&str> = mine.iter().filter(|n| !seen(n)).map(|n| n.as_str()).collect();
    let some = hidden[..hidden.len().min(20)].join(", ");
    println!("Hidden: all proofs, and the {} other declarations that they need: {some}{}", hidden.len(), if hidden.len() > 20 { ", …" } else { "" });
    // Try it without a proof.
    let input = postcard::to_allocvec(&run).map_err(|e| e.to_string())?;
    let (journal, cycles) = margin_prove::execute(&guest, &input, &[])?;
    if journal != margin_run::journal_bytes(&published.journal) {
        return Err("the guest gave another journal".into());
    }
    println!("The guest accepts: {} million cycles", cycles.div_ceil(1_000_000));
    let published = postcard::to_allocvec(&published).map_err(|e| e.to_string())?;
    if x.prepare {
        let [input_file, proof, public] = ["input.bin", "proof.bin", "published.bin"].map(|f| files.private.join(f));
        write_secret(&input_file, &input)?;
        at(&public, std::fs::write(&public, published))?;
        println!(
            "Now, on a machine that may see the proofs:\n  margin-prove {} {} {}\nand then:\n  margin pack {2} {} {}",
            x.guest.display(),
            input_file.display(),
            proof.display(),
            public.display(),
            files.receipt.display()
        );
        return Ok(());
    }
    println!("Proving");
    let proof = prove_input(&guest, &input)?;
    at(&files.receipt, std::fs::write(&files.receipt, file::join(&proof, &published)))?;
    println!("Done. Publish {}", files.receipt.display());
    Ok(())
}

/// RISC Zero's receipt of a run.
fn prove_input(guest: &[u8], input: &[u8]) -> Result<Vec<u8>, Error> {
    let image = risc0_binfmt::compute_image_id(guest).map_err(|e| e.to_string())?;
    let r = margin_prove::prove(guest, input, &[])?;
    r.verify(image).map_err(|e| format!("the receipt does not verify: {e}"))?;
    bincode::serialize(&r).map_err(|e| e.to_string())
}

/// The receipt, checked, as the reader's Lean writes it.
fn show_lean(receipt: &Path, project: Option<&Path>, full: bool) -> Result<String, Error> {
    let receipt = at(receipt, std::fs::read(receipt))?;
    let accepted = margin_verifier::check::check_release(&receipt).map_err(|e| format!("REFUSED: {e}"))?;
    let Published { journal, leaves } = postcard::from_bytes(file::split(&receipt)?.1).map_err(|e| e.to_string())?;
    let env = lean::environment(&hex(&journal.env))?;
    let tmp = std::env::temp_dir().join(format!("margin-show-{}", hex(&random()?[..8])));
    at(&tmp, std::fs::DirBuilder::new().mode(0o700).create(&tmp))?;
    let shown = lean::show(&leaves, &env, project, &tmp);
    at(&tmp, std::fs::remove_dir_all(&tmp))?;
    let (shown, count) = shown?;
    Ok(format!(
        "ACCEPTED\n\n{}\n{}\nTerms: {} in usual notation, {} with all arguments, {} in full.\n\n{}",
        accepted.report, lean::LEGEND, count.short, count.explicit, count.full, shown.words(full)
    ))
}

fn go() -> Result<(), Error> {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let (command, args) = args.split_first().ok_or(USAGE)?;
    let (mut words, mut options, mut prepare, mut all, mut full) = (Vec::new(), Vec::new(), false, false, false);
    let mut it = args.iter().map(|a| a.as_str());
    while let Some(a) = it.next() {
        match a {
            "--prepare" => prepare = true,
            "--all" if command == "prove" => all = true,
            "--full" if command == "verify" || command == "show" => full = true,
            "--guest" | "--key" | "--out" | "--project" | "--env" | "--note" => options.push((a, it.next().ok_or(USAGE)?)),
            _ if a.starts_with('-') => return Err(USAGE.into()),
            _ => words.push(a),
        }
    }
    let option = |n: &str| options.iter().find(|o| o.0 == n).map(|o| o.1);
    let need = |n: &str| option(n).ok_or_else(|| format!("{n} is missing\n{USAGE}"));
    let read = |f: &str| at(Path::new(f), std::fs::read(f));
    match (command.as_str(), &words[..]) {
        ("key", [file]) if options.is_empty() && !prepare => {
            write_secret(Path::new(file), (hex(&random()?) + "\n").as_bytes())?;
            println!("{file}: keep it secret, make a copy, and use it only for Margin");
            Ok(())
        }
        ("image", [guest]) if options.is_empty() && !prepare => {
            let guest = at(Path::new(guest), std::fs::read(guest))?;
            println!("{}", risc0_binfmt::compute_image_id(&guest).map_err(|e| e.to_string())?);
            Ok(())
        }
        ("prove-input", [guest, input, out]) if options.is_empty() && !prepare => {
            at(Path::new(out), std::fs::write(out, prove_input(&read(guest)?, &read(input)?)?))
        }
        ("pack", [proof, published, out]) if options.is_empty() && !prepare => {
            at(Path::new(out), std::fs::write(out, file::join(&read(proof)?, &read(published)?)))
        }
        ("verify", [receipt]) if options.is_empty() && !prepare => {
            let shown = margin_verifier::check::check_release(&read(receipt)?);
            println!("ACCEPTED\n\n{}", shown.map_err(|e| format!("REFUSED: {e}"))?.words(full));
            Ok(())
        }
        ("show", [receipt]) if options.iter().all(|o| o.0 == "--project") && !prepare => {
            let out = show_lean(Path::new(receipt), option("--project").map(Path::new), full)?;
            println!("{out}");
            Ok(())
        }
        ("prove", [modules, names @ ..]) if names.is_empty() == all => prove(&Options {
            modules: modules.split(',').collect(),
            names: (!all).then(|| names.to_vec()),
            guest: Path::new(need("--guest")?),
            key: Path::new(need("--key")?),
            out: Path::new(need("--out")?),
            project: Path::new(option("--project").unwrap_or(".")),
            env: option("--env").map(Path::new),
            note: option("--note").unwrap_or(""),
            prepare,
        }),
        _ => Err(USAGE.into()),
    }
}

fn main() -> ExitCode {
    match go() {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("{e}");
            ExitCode::FAILURE
        }
    }
}
