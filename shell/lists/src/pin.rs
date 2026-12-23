//! Entries that nobody has to sign: whoever runs this computes them, and pins them
//! (`docs/trust-lists-v2.md`, "Pinning and recheck").
use crate::env::{self, Package};
use crate::{commit, image, kernel_id, pretty, Error, ROOT};
use serde_json::json;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

/// Run it. What it prints goes to the standard error: the standard output is for an entry.
fn run(c: &mut Command) -> Result<(), Error> {
    let what = format!("{c:?}");
    match c.stdout(std::io::stderr()).status() {
        Ok(s) if s.success() => Ok(()),
        Ok(s) => Err(format!("{what}: {s}")),
        Err(e) => Err(format!("{what}: {e}")),
    }
}

/// The guest of these sources, built in RISC Zero's image (`docker-tag`), from nothing: `dir` is new.
pub fn guest(dir: &Path) -> Result<PathBuf, Error> {
    // The committed files alone, so that nothing else of this directory is in the build.
    let (commit, src, tar) = (commit()?, dir.join("src"), dir.join("src.tar"));
    let err = |e: std::io::Error| e.to_string();
    run(Command::new("git").args(["-C", ROOT, "archive", "--output"]).arg(&tar).arg(commit))?;
    std::fs::create_dir(&src).map_err(err)?;
    run(Command::new("tar").arg("-xf").arg(&tar).arg("-C").arg(&src))?;
    eprintln!("building the guest in Docker: a first time can take an hour");
    let mut cargo = Command::new("cargo");
    for v in ["MARGIN_PREBUILT", "RISC0_DOCKER_CONTAINER_TAG", "RISC0_SKIP_BUILD"] {
        cargo.env_remove(v);
    }
    let build = dir.join("build");
    run(cargo
        .current_dir(src.join("shell/zkvm"))
        .env("MARGIN_REPRODUCIBLE", "1")
        .args(["build", "--release", "--locked", "-p", "margin-guest-methods", "--target-dir"])
        .arg(&build))?;
    let (made, kept) = ("riscv-guest/margin-guest-methods/margin-guest/riscv32im-risc0-zkvm-elf/docker", "margin-guest.bin");
    let guest = dir.join(kept);
    std::fs::rename(build.join(made).join(kept), &guest).map_err(|e| format!("the guest that was built: {e}"))?;
    std::fs::remove_dir_all(&build).map_err(err)?;
    std::fs::remove_dir_all(&src).map_err(err)?;
    std::fs::remove_file(&tar).map_err(err)?;
    Ok(guest)
}

/// A new directory, by its full path. Not inside these sources, which must stay as committed.
pub fn new_dir(dir: &Path) -> Result<PathBuf, Error> {
    let err = |e| format!("{}: {e}", dir.display());
    commit()?;
    let parent = dir.parent().filter(|p| !p.as_os_str().is_empty()).unwrap_or(Path::new("."));
    if parent.canonicalize().map_err(err)?.starts_with(Path::new(ROOT).canonicalize().map_err(err)?) {
        return Err(format!("{}: choose a directory outside Margin's sources", dir.display()));
    }
    std::fs::create_dir(dir).and_then(|()| dir.canonicalize()).map_err(err)
}

/// What `git` prints.
fn git(dir: &Path, args: &[&str]) -> Result<Vec<u8>, Error> {
    let out = Command::new("git").arg("-C").arg(dir).args(args).output().map_err(|e| format!("git: {e}"))?;
    match out.status.success() {
        true => Ok(out.stdout),
        false => Err(format!("git {}: {}", args.join(" "), String::from_utf8_lossy(&out.stderr))),
    }
}

/// The commit that `spec`, `URL@COMMIT`, names, in the new directory `dir`. Git checks that the files
/// are those of the commit.
pub fn package(dir: &Path, spec: &str) -> Result<Package, Error> {
    let bad = || format!("{spec}: not URL@COMMIT, with the 40 digits of the commit");
    let (url, rev) = spec.rsplit_once('@').ok_or_else(bad)?;
    if rev.len() != 40 || !rev.bytes().all(|c| c.is_ascii_hexdigit()) || !url.starts_with("https://") {
        return Err(bad());
    }
    std::fs::create_dir(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    git(dir, &["init", "-q"])?;
    git(dir, &["fetch", "-q", "--depth", "1", url, rev])?;
    git(dir, &["checkout", "-q", "--detach", rev])?;
    let manifest = git(dir, &["show", &format!("{rev}:lake-manifest.json")])?;
    let m: serde_json::Value = serde_json::from_slice(&manifest).map_err(|e| format!("lake-manifest.json: {e}"))?;
    let name = m["name"].as_str().ok_or("lake-manifest.json has no name")?.to_string();
    Ok(Package { name, url: url.into(), rev: rev.into(), manifest })
}

/// Build `module` of the package in `dir` with the `lake` next to `lean`; where its modules are.
/// **This runs the code of the packages.** With `cache`, it takes Mathlib's build from its servers.
fn build(lean: &Path, dir: &Path, module: &str, cache: bool) -> Result<String, Error> {
    let bin = lean.parent().ok_or("not the path of `lean`")?;
    let old = std::env::var_os("PATH").unwrap_or_default();
    let path = std::env::join_paths([bin.to_path_buf()].into_iter().chain(std::env::split_paths(&old)));
    let path = path.map_err(|e| e.to_string())?;
    let lake = |args: &[&str]| {
        let mut c = Command::new(bin.join("lake"));
        for v in ["LEAN_PATH", "LEAN_SYSROOT", "ELAN_TOOLCHAIN"] {
            c.env_remove(v);
        }
        c.current_dir(dir).env("PATH", &path).args(args);
        c
    };
    if cache {
        run(&mut lake(&["exe", "cache", "get"]))?;
        run(&mut lake(&["build", module]))?;
    } else {
        run(&mut lake(&["build", "--no-cache", module]))?;
    }
    let out = lake(&["env", "printenv", "LEAN_PATH"]).output().map_err(|e| format!("lake: {e}"))?;
    if !out.status.success() {
        return Err("lake env: it failed".into());
    }
    // Lake uses the commits of the manifest. It keeps a changed file if one was there: none was.
    if !git(dir, &["status", "--porcelain", "--untracked-files=no"])?.is_empty() {
        return Err("the build changed the package's files".into());
    }
    Ok(String::from_utf8_lossy(&out.stdout).trim().into())
}

/// The export of `module`, in `dir`: of Lean; or of the package `spec`, built there.
pub fn export(dir: &Path, lean: &Path, module: &str, spec: Option<&str>, cache: bool) -> Result<(PathBuf, Option<Package>), Error> {
    let file = dir.join("export.ndjson");
    let Some(spec) = spec else {
        margin_prover::export::lean_export(lean, None, &[module], &file)?;
        return Ok((file, None));
    };
    let src = dir.join("package");
    let package = package(&src, spec)?;
    let lean_path = build(lean, &src, module, cache)?;
    margin_prover::export::lean_export(lean, Some(&lean_path), &[module], &file)?;
    std::fs::remove_dir_all(&src).map_err(|e| e.to_string())?;
    Ok((file, Some(package)))
}

/// How the environment was made, as the command that makes it again. An entry made with `cache` says
/// so: Lean checks its proofs again, but that its definitions are those of the source is not checked.
pub fn rebuild(module: &str, spec: Option<&str>, cache: bool) -> String {
    let package = spec.map(|s| format!(" --package {s}")).unwrap_or_default();
    let cache = if cache { " --cache yes" } else { "" };
    format!("margin-lists pin NEW-DIR --lean LEAN --module {module}{package}{cache}")
}

/// The environment's entry, and in the new directory `dir` its index. `file`: an export that is there
/// already, made as `rebuild` says; then no code of a package runs here.
pub fn env(dir: &Path, lean: &str, module: &str, spec: Option<&str>, cache: bool, file: Option<&str>) -> Result<crate::Source, Error> {
    let path = Path::new(lean).canonicalize().map_err(|e| format!("{lean}: {e}"))?;
    let dir = new_dir(dir)?;
    let (made, package) = match file {
        Some(f) => (PathBuf::from(f), spec.map(|s| package(&dir.join("package"), s)).transpose()?),
        None => export(&dir, &path, module, spec, cache)?,
    };
    let (s, index) = env::entry(&path.to_string_lossy(), &made, package.as_ref(), &rebuild(module, spec, cache))?;
    std::fs::write(dir.join("env.index"), index.to_bytes()).map_err(|e| format!("env.index: {e}"))?;
    Ok(s)
}

/// Make, in the new directory `dir`, the two pinned entries (this guest; `module` of Lean, and all
/// that it imports; or of the package `spec`), a configuration that uses them and no signed list, and
/// the environment's index, for `margin prove`.
pub fn pin(dir: &Path, lean: &str, module: &str, spec: Option<&str>, cache: bool) -> Result<String, Error> {
    let lean = Path::new(lean).canonicalize().map_err(|e| format!("{lean}: {e}"))?;
    let dir = new_dir(dir)?;
    // What the image needs, before the hours that an environment can take.
    let docker = Command::new("docker").arg("info").stdout(Stdio::null()).stderr(Stdio::null()).status();
    if !docker.is_ok_and(|s| s.success()) {
        return Err("`docker info` fails: the image's build needs Docker. (`margin-lists env` does not.)".into());
    }
    let (export, package) = export(&dir, &lean, module, spec, cache)?;
    let (env, index) = env::entry(&lean.to_string_lossy(), &export, package.as_ref(), &rebuild(module, spec, cache))?;
    // Kept also if the image fails: for Mathlib, these took an hour.
    std::fs::write(dir.join("env.index"), index.to_bytes()).map_err(|e| format!("env.index: {e}"))?;
    std::fs::write(dir.join("env.json"), pretty(&json!(env)) + "\n").map_err(|e| format!("env.json: {e}"))?;
    let env = env.entry;
    std::fs::remove_file(&export).map_err(|e| e.to_string())?;
    let image = image(&dir, "", "1970-01-01T00:00:00Z")?;
    // `entry` ran the kernel of these sources, the guest's only one, on the nested blocks.
    let pair = [&image["image_id"], &env["env_root"]];
    let pinned = json!({"format": 2, "checkers": [image], "envs": [env], "pairs": [pair]});
    let config = json!({
        "format": 2, "list_key": null, "min_sequence": 0,
        "require": [[kernel_id()]], "env_require": [env["checked_by"]],
    });
    let write = |n: &str, v| std::fs::write(dir.join(n), pretty(v) + "\n").map_err(|e| format!("{n}: {e}"));
    write("pinned.json", &pinned)?;
    write("config.json", &config)?;
    let text = |v: &serde_json::Value| v.as_str().unwrap_or_default().to_string();
    Ok(format!("image {}\nenvironment {}", text(pair[0]), text(pair[1])))
}

#[test]
fn an_entry_says_how_it_was_made() {
    let source = rebuild("Mathlib", Some("https://x@y"), false);
    assert_eq!(source, "margin-lists pin NEW-DIR --lean LEAN --module Mathlib --package https://x@y");
    assert_eq!(rebuild("Mathlib", Some("https://x@y"), true), format!("{source} --cache yes"));
}

#[test]
fn an_entry_has_the_output_alone() {
    let own = std::env::args().next().unwrap();
    if std::env::var_os("MARGIN_TEST_RUN").is_some() {
        return run(Command::new("echo").arg("from-the-build")).unwrap();
    }
    let args = ["--exact", "pin::an_entry_has_the_output_alone", "--nocapture"];
    let out = Command::new(own).args(args).env("MARGIN_TEST_RUN", "1").output().unwrap();
    let has = |b: &[u8]| String::from_utf8_lossy(b).contains("from-the-build");
    assert!(out.status.success() && has(&out.stderr) && !has(&out.stdout));
}
