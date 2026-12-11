//! `margin-envbuild` — environment roots and caches, prover inputs, native pre-check,
//! statement matching. (The `margin` CLI offers the same commands plus proving.)
//!
//! ```text
//! margin-envbuild root    <env.ndjson|env.cache>
//! margin-envbuild cache   <env.ndjson> <out.cache>
//! margin-envbuild prepare [--reachable | --open-theorems] [--owner HEX] <env> <project.ndjson> <input.bin> <claim>...
//! margin-envbuild check   <input.bin> [--journal-out journal.bin]
//! margin-envbuild match   <receipt.bin> <checkers.json> <envs.json> <env> <statement.ndjson> <claim>...
//! margin-envbuild match-journal <journal.bin> <env> <statement.ndjson> <claim>...
//! margin-envbuild release-pubkey <release.key>                 release public key (PEM)
//! margin-envbuild release-sign   <release.key> <file>...        writes <file>.ml-dsa-87.sig
//! margin-envbuild release-verify <release.pem> <file> <sig>
//! ```
//!
//! `*.ndjson` files are lean4export (format 3.1) outputs. An environment is either a
//! lean4export file of the trusted library (for example `lean4export Mathlib`) or a cache
//! built from one with `cache`. By default, `prepare` opens in full only the library
//! declarations the kernel consults (found by a recorded native run) and everything else
//! as a statement. `--reachable` opens everything reachable (theorems as statements);
//! `--open-theorems` also opens theorems in full.

use margin_canon::Arena;
use margin_envbuild::*;
use margin_journal::Journal;
use std::process::ExitCode;

fn main() -> ExitCode {
    let mut args: Vec<String> = std::env::args().skip(1).collect();
    let mut flag = |f: &str| args.iter().position(|a| a == f).map(|p| args.remove(p)).is_some();
    let mode = match (flag("--open-theorems"), flag("--reachable")) {
        (true, _) => OpenMode::Reachable { open_theorems: true },
        (false, true) => OpenMode::Reachable { open_theorems: false },
        _ => OpenMode::default(),
    };
    let owner = match args.iter().position(|a| a == "--owner") {
        Some(p) if p + 1 < args.len() => {
            let hexkey = args.remove(p + 1);
            args.remove(p);
            match hex::decode(&hexkey).ok().and_then(|b| <[u8; 32]>::try_from(b).ok()) {
                Some(k) => k,
                None => {
                    eprintln!("error: --owner expects a 32-byte hex public key");
                    return ExitCode::from(2);
                }
            }
        }
        _ => [0; 32],
    };
    let strs: Vec<&str> = args.iter().map(String::as_str).collect();
    let claims_of = |c: &[&str]| c.iter().map(|s| s.to_string()).collect::<Vec<_>>();
    let res: R<()> = match strs.as_slice() {
        ["release-pubkey", k] => read_seed(k).map(|seed| print!("{}", margin_verify::release::public_key_pem(&seed))),
        ["release-sign", k, files @ ..] if !files.is_empty() => read_seed(k).and_then(|seed| {
            for f in files {
                let sig = margin_verify::release::sign(&seed, &std::fs::read(f).map_err(|e| format!("{f}: {e}"))?);
                std::fs::write(format!("{f}.ml-dsa-87.sig"), sig).map_err(|e| format!("{f}.ml-dsa-87.sig: {e}"))?;
                println!("signed {f}");
            }
            Ok(())
        }),
        ["release-verify", pem, f, sig] => (|| -> R<()> {
            let rd = |p: &str| std::fs::read(p).map_err(|e| format!("{p}: {e}"));
            margin_verify::release::verify(&String::from_utf8_lossy(&rd(pem)?), &rd(f)?, &rd(sig)?)?;
            println!("signature OK: {f}");
            Ok(())
        })(),
        ["root", p] => load_any_env(p, &mut Arena::new()).map(|env| {
            println!("declarations: {}", env.decls.len());
            println!("env_root:     {}", hex::encode(env.tree.root));
        }),
        ["cache", src, out] => {
            let env = env_from_export(src, &mut Arena::new());
            env.and_then(|env| {
                save_env(&env, out)?;
                println!("wrote {out}\nenv_root: {}", hex::encode(env.tree.root));
                Ok(())
            })
        }
        ["prepare", env, proj, out, claims @ ..] if !claims.is_empty() => (|| {
            let mut arena = Arena::new();
            let env = load_any_env(env, &mut arena)?;
            let proj = read_export(proj, &mut arena)?;
            let user = split_user(&env, &arena, proj)?;
            let p = prepare(&env, &arena, &user, &claims_of(claims), owner, mode)?;
            let bytes = p.input.encode();
            std::fs::write(out, &bytes).map_err(|e| format!("{out}: {e}"))?;
            eprintln!(
                "wrote {out}: {} user declarations; environment: {} full + {} statement-only; {} bytes",
                p.user, p.env_full, p.env_header, bytes.len()
            );
            Ok(())
        })(),
        ["check", p, rest @ ..] => (|| {
            let bytes = std::fs::read(p).map_err(|e| format!("{p}: {e}"))?;
            let input = margin_checker::ProverInput::decode(&bytes).map_err(|e| e.to_string())?;
            let journal = check(&input)?;
            if let ["--journal-out", j] = rest {
                std::fs::write(j, journal.encode()).map_err(|e| format!("{j}: {e}"))?;
            }
            let report = margin_verify::render_journal(&journal).map_err(|e| e.to_string())?;
            println!("ACCEPTED (native pre-check, no proof)\n\n{report}");
            Ok(())
        })(),
        ["match", receipt, checkers, envs, env, stmt, claims @ ..] if !claims.is_empty() => (|| {
            let read = |p: &str| std::fs::read_to_string(p).map_err(|e| format!("{p}: {e}"));
            let accepted = margin_verify::load_checkers(&read(checkers)?).map_err(|e| e.to_string())?;
            let envs = margin_verify::load_environments(&read(envs)?).map_err(|e| e.to_string())?;
            let bytes = std::fs::read(receipt).map_err(|e| format!("{receipt}: {e}"))?;
            let v = margin_verify::verify_receipt(&bytes, &accepted, &envs).map_err(|e| format!("INVALID: {e}"))?;
            eprintln!("receipt VALID: checker {}, environment {}", v.checker.name, v.environment.name);
            let mut arena = Arena::new();
            let env = load_any_env(env, &mut arena)?;
            let stmt = read_export(stmt, &mut arena)?;
            println!("{}", match_journal(&v.journal, &env, &mut arena, stmt, &claims_of(claims))?);
            Ok(())
        })(),
        ["match-journal", j, env, stmt, claims @ ..] if !claims.is_empty() => (|| {
            let b = std::fs::read(j).map_err(|e| format!("{j}: {e}"))?;
            let journal = Journal::decode(&b).map_err(|e| e.to_string())?;
            eprintln!("NOTE: journal only, no receipt verification");
            let mut arena = Arena::new();
            let env = load_any_env(env, &mut arena)?;
            let stmt = read_export(stmt, &mut arena)?;
            println!("{}", match_journal(&journal, &env, &mut arena, stmt, &claims_of(claims))?);
            Ok(())
        })(),
        ["upgrade-input", inp, out] => (|| {
            let b = std::fs::read(inp).map_err(|e| format!("{inp}: {e}"))?;
            let up = upgrade_inp4(&b).map_err(|e| format!("{inp}: {e}"))?;
            std::fs::write(out, up.encode()).map_err(|e| format!("{out}: {e}"))?;
            eprintln!("upgraded {inp} (INP4) -> {out} (INP5)");
            Ok(())
        })(),
        _ => Err("usage: see the header of crates/envbuild/src/main.rs".into()),
    };
    match res {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("error: {e}");
            ExitCode::FAILURE
        }
    }
}

/// Read an INP4 prover input (full openings without header hash) and recompute the
/// header hashes: the INP5 equivalent.
fn upgrade_inp4(b: &[u8]) -> Result<margin_checker::ProverInput, margin_canon::wire::Error> {
    use margin_canon::wire::{Error, Reader};
    use margin_checker::{DepOpening, EnvEntry, Opening};
    let mut r = Reader::new(b);
    if r.raw(4)? != b"INP4" {
        return Err(Error::BadMagic);
    }
    let entry = |r: &mut Reader| -> Result<EnvEntry, Error> {
        let opening = match r.u8()? {
            0 => {
                let bytes = r.bytes()?.to_vec();
                let mut a = Arena::new();
                let d = margin_canon::decode_decl_trusted(&bytes, &mut a)?;
                let header_hash = margin_checker::env::header_of(&d)
                    .map_or_else(|| margin_canon::decl_hash(&bytes), |h| margin_canon::decl_hash(&margin_canon::encode_decl(&a, &h)));
                Opening::Full { bytes, header_hash }
            }
            1 => Opening::Header { header: r.bytes()?.to_vec(), full_hash: r.array32()? },
            t => return Err(Error::BadTag(t)),
        };
        Ok(EnvEntry { opening, axioms: r.names()? })
    };
    let env_root = r.array32()?;
    let owner = r.array32()?;
    let self_id = r.array32()?;
    let module = r.name()?;
    let claimed = r.names()?;
    let n = r.count()?;
    let env_decls = (0..n).map(|_| entry(&mut r)).collect::<Result<_, _>>()?;
    let env_proof = margin_canon::merkle::MultiProof::decode(&mut r)?;
    let n = r.count()?;
    let mut deps = Vec::with_capacity(n);
    for _ in 0..n {
        let journal = r.bytes()?.to_vec();
        let k = r.count()?;
        let entries = (0..k).map(|_| entry(&mut r)).collect::<Result<_, _>>()?;
        let proof = margin_canon::merkle::MultiProof::decode(&mut r)?;
        deps.push(DepOpening { journal, entries, proof });
    }
    let n = r.count()?;
    let user_decls = (0..n).map(|_| r.bytes().map(<[u8]>::to_vec)).collect::<Result<_, _>>()?;
    r.finish()?;
    Ok(margin_checker::ProverInput { env_root, owner, self_id, module, claimed, env_decls, env_proof, deps, user_decls })
}

/// A 32-byte secret seed, hex on the first line of the file.
fn read_seed(path: &str) -> R<[u8; 32]> {
    let text = std::fs::read_to_string(path).map_err(|e| format!("{path}: {e}"))?;
    let bytes = hex::decode(text.trim()).map_err(|e| format!("{path}: {e}"))?;
    <[u8; 32]>::try_from(bytes).map_err(|_| format!("{path}: expected 32 bytes of hex"))
}
