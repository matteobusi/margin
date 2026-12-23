//! `margin-verify CONFIG RECEIPT PUBLISHED [--lists DIR] [--pinned FILE] [--full]`; or without `CONFIG`:
//! with the entries of this release.
use margin_verifier::check::{check, hex, now, CONFIG, PINNED};
use margin_verifier::lists::{read_lists, read_policy, Extra, ListFiles};
use std::path::Path;
use std::process::ExitCode;

fn read(path: impl AsRef<Path>) -> Result<Vec<u8>, String> {
    std::fs::read(&path).map_err(|e| format!("{}: {e}", path.as_ref().display()))
}

fn go() -> Result<String, String> {
    let usage = "usage: margin-verify RECEIPT PUBLISHED [--full]\n       margin-verify CONFIG RECEIPT PUBLISHED [--lists DIR] [--pinned FILE] [--full]\n\n--full: also show the declarations that cannot change what the others say.";
    let args: Vec<String> = std::env::args().skip(1).collect();
    let (mut files, mut lists, mut pinned, mut full) = (Vec::new(), None, None, false);
    let mut it = args.iter();
    while let Some(a) = it.next() {
        match a.as_str() {
            "--lists" => lists = Some(it.next().ok_or(usage)?),
            "--pinned" => pinned = Some(read(it.next().ok_or(usage)?)?),
            "--full" => full = true,
            _ if a.starts_with('-') => return Err(usage.into()),
            _ => files.push(a),
        }
    }
    let (config, receipt, published) = match files[..] {
        [config, receipt, published] => (read(config)?, receipt, published),
        [receipt, published] if lists.is_none() && pinned.is_none() => {
            pinned = Some(PINNED.into());
            (CONFIG.into(), receipt, published)
        }
        _ => return Err(usage.into()),
    };
    let mut extra = Extra::default();
    let policy = read_policy(&config, pinned.as_deref(), &mut extra)?;
    let lists = match lists {
        None => None,
        Some(dir) => {
            let file = |n: &str| read(Path::new(dir).join(n));
            let files = ListFiles {
                manifest: file("manifest.json")?,
                signature: file("manifest.sig.json")?,
                checkers: file("checkers.json")?,
                envs: file("envs.json")?,
            };
            let l = read_lists(&files, &mut extra)?;
            println!("lists: sequence {}, SHA-256 {}", l.lists.sequence, hex(&margin_run::sha256(&files.manifest)));
            Some(l)
        }
    };
    Ok(check(&policy, lists.as_ref(), &extra, now()?, &read(receipt)?, &read(published)?)?.words(full))
}

fn main() -> ExitCode {
    match go() {
        Ok(s) => {
            println!("ACCEPTED\n\n{s}");
            ExitCode::SUCCESS
        }
        Err(e) => {
            eprintln!("REFUSED: {e}");
            ExitCode::FAILURE
        }
    }
}
