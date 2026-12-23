//! Entries that nobody has to sign: whoever runs this computes them, and pins them
//! (`docs/trust-lists-v2.md`, "Pinning and recheck").
use crate::{commit, env, image, kernel_id, pretty, Error, ROOT};
use serde_json::json;
use std::path::{Path, PathBuf};
use std::process::Command;

fn run(c: &mut Command) -> Result<(), Error> {
    let what = format!("{c:?}");
    match c.status() {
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

/// A new directory, by its full path.
pub fn new_dir(dir: &Path) -> Result<PathBuf, Error> {
    std::fs::create_dir(dir).and_then(|()| dir.canonicalize()).map_err(|e| format!("{}: {e}", dir.display()))
}

/// Make, in the new directory `dir`, the two pinned entries (this guest; `module` of Lean, and all
/// that it imports) and a configuration that uses them and no signed list.
pub fn pin(dir: &Path, lean: &str, module: &str) -> Result<String, Error> {
    let lean = Path::new(lean).canonicalize().map_err(|e| format!("{lean}: {e}"))?;
    let bin = lean.parent().expect("a file");
    let dir = new_dir(dir)?;
    // The environment first: it is the faster one to fail.
    let export = dir.join("export.ndjson");
    let file = std::fs::File::create(&export).map_err(|e| e.to_string())?;
    // The exporter asks the `lean` on the path where the library is.
    let path = std::env::var_os("PATH").unwrap_or_default();
    let path = std::env::join_paths([bin.to_path_buf()].into_iter().chain(std::env::split_paths(&path)));
    run(Command::new(bin.join("leanexport"))
        .arg(module)
        .env("PATH", path.map_err(|e| e.to_string())?)
        .env_remove("LEAN_PATH")
        .env_remove("LEAN_SYSROOT")
        .stdout(file))?;
    let env = env::entry(&lean.to_string_lossy(), &export, None, &format!("leanexport {module}"))?.entry;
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
