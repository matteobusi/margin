//! `margin-verify CONFIG RECEIPT PUBLISHED [--lists DIR] [--pinned FILE]`
use margin_run::Jr;
use margin_verifier::lists::{read_lists, read_policy, Extra, ListFiles};
use margin_verifier::{show, verify, Published};
use std::path::Path;
use std::process::ExitCode;

fn hex(b: &[u8]) -> String {
    b.iter().map(|b| format!("{b:02x}")).collect()
}

fn read(path: impl AsRef<Path>) -> Result<Vec<u8>, String> {
    std::fs::read(&path).map_err(|e| format!("{}: {e}", path.as_ref().display()))
}

fn report(j: &Jr, extra: &Extra) -> String {
    let env = extra.envs.iter().find(|(r, _)| *r == j.env).map_or("", |(_, words)| words);
    let mut out = format!("image: {}\nenvironment: {env}\n  root {}\n", hex(&j.self_id), hex(&j.env));
    for k in &j.kernels {
        out += &format!("kernel: {} {} ({})\n", show::text(&k.name), show::text(&k.version), hex(&k.source));
    }
    out += &format!("owner (key hash): {}\n", hex(&j.owner));
    for u in &j.uses {
        out += &format!("uses: \"{}\" by {}\n", show::text(&u.module), hex(&u.owner));
    }
    out += &format!("the owner says: module \"{}\", note \"{}\"\n", show::text(&j.module), show::text(&j.note));
    out
}

fn go() -> Result<String, String> {
    let usage = "usage: margin-verify CONFIG RECEIPT PUBLISHED [--lists DIR] [--pinned FILE]";
    let args: Vec<String> = std::env::args().skip(1).collect();
    let (mut files, mut lists, mut pinned) = (Vec::new(), None, None);
    let mut it = args.iter();
    while let Some(a) = it.next() {
        match a.as_str() {
            "--lists" => lists = Some(it.next().ok_or(usage)?),
            "--pinned" => pinned = Some(read(it.next().ok_or(usage)?)?),
            _ if a.starts_with('-') => return Err(usage.into()),
            _ => files.push(a),
        }
    }
    let [config, receipt, published] = files[..] else { return Err(usage.into()) };
    let mut extra = Extra::default();
    let policy = read_policy(&read(config)?, pinned.as_deref(), &mut extra)?;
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
    let receipt = bincode::deserialize(&read(receipt)?).map_err(|e| format!("the receipt: {e}"))?;
    let published: Published = postcard::from_bytes(&read(published)?).map_err(|e| format!("the leaves: {e}"))?;
    let now = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map_err(|e| e.to_string())?;
    verify(&policy, lists.as_ref(), &extra, now.as_secs(), &receipt, &published)?;
    Ok(format!(
        "ACCEPTED\n\n{}\nNames with † are the owner's: compare their numbers, as names can look alike. All others are the environment's.\nx0, x1, … are bound variables. s1, s2, … are repeated parts of a term, written once below it.\n\n{}",
        report(&published.journal, &extra),
        show::leaves(&published.leaves)
    ))
}

fn main() -> ExitCode {
    match go() {
        Ok(s) => {
            println!("{s}");
            ExitCode::SUCCESS
        }
        Err(e) => {
            eprintln!("REFUSED: {e}");
            ExitCode::FAILURE
        }
    }
}
