//! `margin` — prove that Lean accepts your proof, without revealing the proof.
//!
//! ```text
//! margin keygen  <owner.key>                                   new prover key (pseudonymous)
//! margin export  [--project DIR] <Module> <out.ndjson> <decl>... export with Lean's leanexport
//! margin env     cache <env.ndjson> <out.cache> | root <env>   environment cache / root
//! margin prepare [--key K] [--reachable] <env> <project.ndjson> <input.bin> <claim>...
//! margin check   <input.bin>                                   native pre-check, no proof
//! margin execute <input.bin>                                   run the guest without proving: cycle count
//! margin prove   [--cluster URL] [--assume R1,R2] <input.bin> <receipt.bin>  zkVM proof
//! margin build   [--project DIR] [--key K] [--cache DIR] [--jobs N] [--check-only [--cycles]] [--cluster URL]
//!                <env> <RootModule> <receipt.bin> <claim>...  module by module, cached
//! margin run     [--project DIR] [--key K] [--reachable] <env> <Module> <receipt.bin> <claim>...
//!                                                           export + prepare + check + prove
//! margin verify  [--checkers F --envs F [--signers S [--threshold K]]] [--claim C] <receipt.bin>
//! margin match   [--checkers F --envs F [--signers S [--threshold K]]] <receipt.bin> <env> <statement.ndjson> <claim>...
//! margin claim   [--note TEXT] <receipt.bin> <owner.key>       signed authorship claim (JSON)
//! margin image-id | demo <receipt.bin>
//! ```
//!
//! `<env>` is an environment cache (from `margin env cache`) or an NDJSON export.
//! Exports are written by `leanexport`, the exporter shipped with Lean (v4.35.0 and later),
//! run with `lake env`. Set `$MARGIN_EXPORTER` to use another binary in the same format,
//! such as the standalone lean4export for older toolchains (`$MARGIN_LEAN4EXPORT` is still
//! read for compatibility).
//! The default trust lists (accepted checkers and environments) are built in; override
//! them with `--checkers` / `--envs`. With `--signers S.json`, the lists must carry
//! signatures from at least `--threshold` (default 1) of the signers in `S.json`.

use margin_canon::*;
use margin_checker::ProverInput;
use margin_envbuild as eb;
use margin_methods::{MARGIN_GUEST_ELF, MARGIN_GUEST_ID};
use risc0_zkvm::{sha::Digest, ExecutorEnv, Prover, ProverOpts};
use std::process::{Command, ExitCode};

mod build;

type R<T> = Result<T, Box<dyn std::error::Error>>;

/// A proving cluster with RISC Zero's Bonsai REST API (for example a self-hosted Bento).
/// The cluster sees the prover input: use it for public developments, or on machines you
/// trust.
pub struct Cluster {
    pub url: String,
    pub key: String,
}

const DEFAULT_CHECKERS: &str = include_str!("../../../web/public/checkers.json");
const DEFAULT_ENVS: &str = include_str!("../../../web/public/envs.json");

fn image_id_hex() -> String {
    hex::encode(Digest::from(MARGIN_GUEST_ID).as_bytes())
}

/// Segment size (log2 of cycles per segment). Larger segments page memory in and out
/// less often (fewer total cycles) but need more prover memory (GPU memory on CUDA).
/// The proved computation is the same; receipts are identical in meaning.
fn segment_po2() -> u32 {
    static PO2: std::sync::OnceLock<u32> = std::sync::OnceLock::new();
    *PO2.get_or_init(|| {
        if let Some(p) = std::env::var("MARGIN_SEGMENT_PO2").ok().and_then(|v| v.parse().ok()) {
            return p;
        }
        let p = default_segment_po2();
        if cfg!(feature = "cuda") {
            eprintln!("segment size 2^{p} (set MARGIN_SEGMENT_PO2 to override)");
        }
        p
    })
}

/// Segment size (log2 of cycles). Larger segments page memory in and out less often
/// (fewer cycles, faster proving) but need more GPU and host memory. On CUDA builds:
/// 2^22 with at least 40 GB on every GPU and 60 GB of host RAM (a checking-heavy GRH
/// module: 2.0 G cycles at 2^20, 1.6 G at 2^21, 1.36 G at 2^22), 2^20 below 16 GB of GPU
/// memory, otherwise 2^21. 2^20 on CPU. Override with `MARGIN_SEGMENT_PO2`; it does not
/// change the receipt or what it proves.
fn default_segment_po2() -> u32 {
    if !cfg!(feature = "cuda") {
        return 20;
    }
    let gpu_mib = std::process::Command::new("nvidia-smi")
        .args(["--query-gpu=memory.total", "--format=csv,noheader,nounits"])
        .output()
        .ok()
        .filter(|o| o.status.success())
        .and_then(|o| String::from_utf8(o.stdout).ok())
        .and_then(|s| s.lines().filter_map(|l| l.trim().parse::<u64>().ok()).min());
    let ram_gib = std::fs::read_to_string("/proc/meminfo").ok().and_then(|m| {
        m.lines()
            .find_map(|l| l.strip_prefix("MemTotal:"))
            .and_then(|v| v.trim().trim_end_matches("kB").trim().parse::<u64>().ok())
            .map(|kb| kb >> 20)
    });
    match (gpu_mib, ram_gib) {
        (Some(g), Some(r)) if g >= 40_000 && r >= 60 => 22,
        (Some(g), _) if g < 16_000 => 20,
        _ => 21,
    }
}

/// Prove a prover input, with module receipts as assumptions, into a succinct receipt
/// without assumptions (RISC Zero resolves them). Locally, or on a cluster.
pub(crate) fn prove_receipt(input: &[u8], assumptions: &[risc0_zkvm::Receipt], cluster: Option<&Cluster>) -> R<(risc0_zkvm::Receipt, String)> {
    let mut b = ExecutorEnv::builder();
    b.segment_limit_po2(segment_po2());
    b.write_slice(&[u32::try_from(input.len())?]).write_slice(input);
    for r in assumptions {
        b.add_assumption(r.clone());
    }
    let env = b.build()?;
    let t = std::time::Instant::now();
    let prover: std::rc::Rc<dyn Prover> = match cluster {
        Some(c) => {
            // bonsai-sdk reads its endpoint from the environment.
            std::env::set_var("BONSAI_API_URL", &c.url);
            std::env::set_var("BONSAI_API_KEY", &c.key);
            std::rc::Rc::new(risc0_zkvm::BonsaiProver::new("margin"))
        }
        None => std::rc::Rc::new(risc0_zkvm::LocalProver::new("margin")),
    };
    // Succinct: one constant-size receipt. Composite receipts leak the segment count.
    let info = prover.prove_with_opts(env, MARGIN_GUEST_ELF, &ProverOpts::succinct())?;
    // Fails if an assumption were left unresolved.
    info.receipt.verify(MARGIN_GUEST_ID)?;
    let stats = format!("{} cycles in {:.1?}", info.stats.total_cycles, t.elapsed());
    Ok((info.receipt, stats))
}

fn prove(input: &[u8], out: &str, cluster: Option<&Cluster>) -> R<()> {
    let (receipt, stats) = prove_receipt(input, &[], cluster)?;
    std::fs::write(out, bincode::serialize(&receipt)?)?;
    eprintln!("proved: {stats}");
    eprintln!("image id: {}", image_id_hex());
    eprintln!("wrote {out}");
    Ok(())
}

/// Execute a prover input without proving: padded cycle count. Assumed module receipts
/// are given as unresolved assumptions (their journals), so no receipt is needed.
pub(crate) fn execute_cycles(input: &[u8]) -> R<u64> {
    let parsed = ProverInput::decode(input).map_err(|e| e.to_string())?;
    let mut b = ExecutorEnv::builder();
    b.segment_limit_po2(segment_po2());
    b.write_slice(&[u32::try_from(input.len())?]).write_slice(input);
    for d in &parsed.deps {
        b.add_assumption(risc0_zkvm::ReceiptClaim::ok(Digest::from(parsed.self_id), d.journal.clone()));
    }
    let info = risc0_zkvm::default_executor().execute(b.build()?, MARGIN_GUEST_ELF)?;
    Ok(info.segments.iter().map(|s| 1u64 << s.po2).sum())
}

/// Run the guest without proving (fast): reports cycles, so users can estimate cost.
fn execute(input: &[u8]) -> R<()> {
    // A module input's imports are left as unresolved assumptions (as in `build --cycles`):
    // execution does not need their receipts, only proving does.
    let parsed = ProverInput::decode(input).map_err(|e| e.to_string())?;
    let mut b = ExecutorEnv::builder();
    b.segment_limit_po2(segment_po2()).write_slice(&[u32::try_from(input.len())?]).write_slice(input);
    for d in &parsed.deps {
        b.add_assumption(risc0_zkvm::ReceiptClaim::ok(Digest::from(parsed.self_id), d.journal.clone()));
    }
    let env = b.build()?;
    let t = std::time::Instant::now();
    let info = risc0_zkvm::default_executor().execute(env, MARGIN_GUEST_ELF)?;
    let cycles: u64 = info.segments.iter().map(|s| 1u64 << s.po2).sum();
    eprintln!("executed in {:.1?}: {} segments, ~{} cycles (padded)", t.elapsed(), info.segments.len(), cycles);
    use risc0_zkvm::sha::Sha256;
    eprintln!("journal sha256: {}", hex::encode(risc0_zkvm::sha::Impl::hash_bytes(&info.journal.bytes).as_bytes()));
    match margin_journal::Journal::decode(&info.journal.bytes) {
        Ok(journal) => println!("{}", margin_verify::render_journal(&journal)?),
        Err(_) => {
            let m = margin_journal::ModJournal::decode(&info.journal.bytes).map_err(|e| e.to_string())?;
            println!("module journal: {} (interface root {})", m.module, hex::encode(m.iface_root));
        }
    }
    Ok(())
}

/// Parsed arguments: positional values plus `--flag value` / `--switch` options.
struct Args {
    pos: Vec<String>,
    opts: std::collections::BTreeMap<String, String>,
    switches: std::collections::BTreeSet<String>,
}

fn parse(args: Vec<String>, with_value: &[&str], switches: &[&str]) -> R<Args> {
    let mut a = Args { pos: vec![], opts: Default::default(), switches: Default::default() };
    let mut it = args.into_iter();
    while let Some(x) = it.next() {
        if with_value.contains(&x.as_str()) {
            let v = it.next().ok_or_else(|| format!("{x} needs a value"))?;
            a.opts.insert(x, v);
        } else if switches.contains(&x.as_str()) {
            a.switches.insert(x);
        } else if x.starts_with("--") {
            return Err(format!("unknown option {x}").into());
        } else {
            a.pos.push(x);
        }
    }
    Ok(a)
}

fn read_key(path: &str) -> R<[u8; 32]> {
    let s = std::fs::read_to_string(path)?;
    let b = hex::decode(s.trim())?;
    Ok(<[u8; 32]>::try_from(b).map_err(|_| "key file must hold 32 bytes of hex")?)
}

fn keygen(out: &str) -> R<()> {
    if std::path::Path::new(out).exists() {
        return Err(format!("{out} exists; refusing to overwrite a key").into());
    }
    let mut sk = [0u8; 32];
    getrandom::fill(&mut sk).map_err(|e| e.to_string())?;
    {
        use std::io::Write;
        let mut opts = std::fs::OpenOptions::new();
        opts.write(true).create_new(true);
        #[cfg(unix)]
        std::os::unix::fs::OpenOptionsExt::mode(&mut opts, 0o600);
        let mut f = opts.open(out)?;
        writeln!(f, "{}", hex::encode(sk))?;
    }
    println!("wrote {out} (keep it secret)");
    println!("receipt owner (hash of the ML-DSA-87 public key): {}", hex::encode(margin_verify::authorship::owner(&sk)));
    Ok(())
}

fn export(project: &str, module: &str, out: &str, decls: &[String]) -> R<()> {
    let tool = std::env::var("MARGIN_EXPORTER")
        .or_else(|_| std::env::var("MARGIN_LEAN4EXPORT"))
        .unwrap_or_else(|_| "leanexport".into());
    let mut cmd = Command::new("lake");
    cmd.current_dir(project).args(["env", &tool, module, "--"]).args(decls);
    let output = cmd.output().map_err(|e| format!("running `lake env {tool}`: {e}"))?;
    if !output.status.success() {
        return Err(format!(
            "`lake env {tool}` failed (Lean before v4.35.0 has no leanexport: set MARGIN_EXPORTER to a lean4export binary):\n{}",
            String::from_utf8_lossy(&output.stderr)
        )
        .into());
    }
    std::fs::write(out, &output.stdout)?;
    eprintln!("exported {module} ({} declarations requested) to {out}", decls.len());
    Ok(())
}

fn prepare(env: &str, project: &str, out: &str, claims: &[String], owner: [u8; 32], mode: eb::OpenMode) -> R<Vec<u8>> {
    let mut arena = Arena::new();
    let env = eb::load_any_env(env, &mut arena)?;
    let proj = eb::read_export(project, &mut arena)?;
    let user = eb::split_user(&env, &arena, proj)?;
    let p = eb::prepare(&env, &arena, &user, claims, owner, mode)?;
    let bytes = p.input.encode();
    std::fs::write(out, &bytes)?;
    eprintln!(
        "prepared {out}: {} user declarations; environment: {} full + {} statement-only; {} bytes",
        p.user, p.env_full, p.env_header, bytes.len()
    );
    Ok(bytes)
}

fn check(input: &[u8]) -> R<margin_journal::Journal> {
    let input = ProverInput::decode(input).map_err(|e| e.to_string())?;
    let t = std::time::Instant::now();
    let j = eb::check(&input)?;
    eprintln!("native pre-check: ACCEPTED ({:.1?})", t.elapsed());
    Ok(j)
}

fn trust(a: &Args) -> R<(Vec<margin_verify::Checker>, Vec<margin_verify::Environment>)> {
    // --signers S.json [--threshold K]: accept the lists only if K signers from S signed
    // them (signature files next to each list). Needs explicit list files.
    if let Some(s) = a.opts.get("--signers") {
        let signers = margin_verify::lists::load_signers(&std::fs::read_to_string(s)?)?;
        let k: usize = a.opts.get("--threshold").map(|t| t.parse()).transpose()?.unwrap_or(1);
        let (Some(c), Some(e)) = (a.opts.get("--checkers"), a.opts.get("--envs")) else {
            return Err("--signers needs --checkers and --envs".into());
        };
        let (ct, cn) = margin_verify::lists::read_signed(std::path::Path::new(c), &signers, k)?;
        let (et, en) = margin_verify::lists::read_signed(std::path::Path::new(e), &signers, k)?;
        eprintln!("trust lists signed by: checkers {}; environments {}", cn.join(", "), en.join(", "));
        return Ok((margin_verify::load_checkers(&ct)?, margin_verify::load_environments(&et)?));
    }
    let read = |k: &str, d: &str| -> R<String> {
        Ok(match a.opts.get(k) {
            Some(p) => std::fs::read_to_string(p)?,
            None => d.to_string(),
        })
    };
    Ok((
        margin_verify::load_checkers(&read("--checkers", DEFAULT_CHECKERS)?)?,
        margin_verify::load_environments(&read("--envs", DEFAULT_ENVS)?)?,
    ))
}

fn verify(a: &Args) -> R<margin_verify::Verified> {
    let [receipt, ..] = a.pos.as_slice() else { return Err("missing receipt".into()) };
    let (checkers, envs) = trust(a)?;
    let v = margin_verify::verify_receipt(&std::fs::read(receipt)?, &checkers, &envs)?;
    Ok(v)
}

/// Real environment from a lean4export file shipped with nanoda:
/// `PUnit` and `Wrap : Prop` with `Wrap.mk : Prop → Wrap`.
/// User code: `theorem secret_lemma : Wrap := Wrap.mk Wrap` and `theorem main : Wrap := secret_lemma`.
fn demo_input() -> Vec<u8> {
    const EXPORT: &str = include_str!("../../../third_party/nanoda_lib/test_resources/ProjFromProp/export");
    let mut a = Arena::new();
    let decls = margin_canon::lean4export::read_ndjson(EXPORT, &mut a).expect("bundled export parses");
    let env = &decls[..2];
    let wrap = a.cnst("Wrap", vec![]);
    let mk = a.cnst("Wrap.mk", vec![]);
    let mk_wrap = a.app(mk, wrap);
    let secret = Decl::Theorem { name: Name::from_dotted("secret_lemma"), lparams: vec![], ty: wrap, val: mk_wrap };
    let lemma = a.cnst("secret_lemma", vec![]);
    let main = Decl::Theorem { name: Name::from_dotted("main"), lparams: vec![], ty: wrap, val: lemma };
    let env_set = margin_checker::Env::build(&a, env.to_vec()).expect("valid environment");
    let all: Vec<usize> = (0..env.len()).collect();
    let (env_decls, env_proof) = env_set.open(&a, &all, &[]);
    ProverInput {
        env_root: env_set.tree.root,
        owner: [0; 32],
        self_id: [0; 32],
        module: Name::from_dotted("Main"),
        claimed: vec![Name::from_dotted("main")],
        env_decls,
        env_proof,
        deps: vec![],
        user_decls: vec![encode_decl(&a, &secret), encode_decl(&a, &main)],
    }
    .encode()
}

/// `--cluster URL`: prove on a Bonsai-API cluster (key from `$MARGIN_CLUSTER_KEY`).
fn cluster(a: &Args) -> Option<Cluster> {
    a.opts.get("--cluster").map(|url| {
        eprintln!("note: proving on {url}; the cluster sees the prover input (your proofs)");
        Cluster { url: url.clone(), key: std::env::var("MARGIN_CLUSTER_KEY").unwrap_or_else(|_| "margin".into()) }
    })
}

/// `--open-theorems`: everything reachable, theorems in full. `--reachable`: everything
/// reachable, theorems as statements (also the default).
fn open_mode(a: &Args) -> eb::OpenMode {
    if a.switches.contains("--open-theorems") {
        eb::OpenMode::Reachable { open_theorems: true }
    } else if a.switches.contains("--reachable") {
        eb::OpenMode::Reachable { open_theorems: false }
    } else {
        eb::OpenMode::default()
    }
}

fn usage() -> R<()> {
    Err("see `margin` usage at the top of zkvm/host/src/main.rs (or the README)".into())
}

fn run(args: Vec<String>) -> R<()> {
    let Some((cmd, rest)) = args.split_first() else { return usage() };
    let rest = rest.to_vec();
    match cmd.as_str() {
        "keygen" => match rest.as_slice() {
            [out] => keygen(out),
            _ => usage(),
        },
        "export" => {
            let a = parse(rest, &["--project"], &[])?;
            let project = a.opts.get("--project").map(String::as_str).unwrap_or(".");
            match a.pos.as_slice() {
                [module, out, decls @ ..] if !decls.is_empty() => export(project, module, out, decls),
                _ => usage(),
            }
        }
        "env" => match rest.iter().map(String::as_str).collect::<Vec<_>>().as_slice() {
            ["cache", src, out] => {
                let env = eb::env_from_export(src, &mut Arena::new())?;
                eb::save_env(&env, out)?;
                println!("wrote {out}\nenv_root: {}", hex::encode(env.tree.root));
                Ok(())
            }
            ["root", p] => {
                let env = eb::load_any_env(p, &mut Arena::new())?;
                println!("declarations: {}\nenv_root: {}", env.decls.len(), hex::encode(env.tree.root));
                Ok(())
            }
            _ => usage(),
        },
        "prepare" => {
            let a = parse(rest, &["--key"], &["--open-theorems", "--reachable"])?;
            let owner = match a.opts.get("--key") {
                Some(k) => margin_verify::authorship::owner(&read_key(k)?),
                None => [0; 32],
            };
            match a.pos.as_slice() {
                [env, project, out, claims @ ..] if !claims.is_empty() => {
                    prepare(env, project, out, claims, owner, open_mode(&a)).map(|_| ())
                }
                _ => usage(),
            }
        }
        "check" => match rest.as_slice() {
            [input] => {
                let j = check(&std::fs::read(input)?)?;
                println!("{}", margin_verify::render_journal(&j)?);
                Ok(())
            }
            _ => usage(),
        },
        "execute" => match rest.as_slice() {
            [input] => execute(&std::fs::read(input)?),
            _ => usage(),
        },
        "prove" => {
            let a = parse(rest, &["--cluster", "--assume"], &[])?;
            let [input, out] = a.pos.as_slice() else { return usage() };
            // Module receipts the input assumes (comma-separated), resolved into the result.
            let assumptions = a
                .opts
                .get("--assume")
                .map(|list| list.split(',').map(|p| Ok(bincode::deserialize(&std::fs::read(p)?)?)).collect::<R<Vec<_>>>())
                .transpose()?
                .unwrap_or_default();
            let (receipt, stats) = prove_receipt(&std::fs::read(input)?, &assumptions, cluster(&a).as_ref())?;
            std::fs::write(out, bincode::serialize(&receipt)?)?;
            eprintln!("proved: {stats}\nimage id: {}\nwrote {out}", image_id_hex());
            Ok(())
        }
        "build" => {
            let a = parse(
                rest,
                &["--project", "--key", "--cache", "--jobs", "--cluster"],
                &["--check-only", "--cycles"],
            )?;
            let [env, root, out, claims @ ..] = a.pos.as_slice() else { return usage() };
            if claims.is_empty() {
                return usage();
            }
            let owner = match a.opts.get("--key") {
                Some(k) => margin_verify::authorship::owner(&read_key(k)?),
                None => [0; 32],
            };
            let check_only = a.switches.contains("--check-only");
            let cluster = cluster(&a);
            // Local proving uses all cores and ~10 GB per job: one job at a time. Checking
            // and cluster proving run in parallel.
            let default_jobs = if check_only || cluster.is_some() {
                std::thread::available_parallelism().map(|n| n.get()).unwrap_or(4)
            } else {
                1
            };
            let project = a.opts.get("--project").cloned().unwrap_or_else(|| ".".into());
            let cache = match a.opts.get("--cache") {
                Some(c) => std::path::PathBuf::from(c),
                None => std::path::Path::new(&project).join(".margin"),
            };
            build::build(&build::BuildOpts {
                project,
                env: env.clone(),
                root: root.clone(),
                claims: claims.to_vec(),
                out: out.clone(),
                owner,
                cache,
                jobs: a.opts.get("--jobs").map(|j| j.parse()).transpose()?.unwrap_or(default_jobs),
                check_only,
                cycles: a.switches.contains("--cycles"),
                cluster,
            })
        }
        "run" => {
            let a = parse(rest, &["--project", "--key"], &["--open-theorems", "--reachable"])?;
            let [env, module, out, claims @ ..] = a.pos.as_slice() else { return usage() };
            if claims.is_empty() {
                return usage();
            }
            let project = a.opts.get("--project").map(String::as_str).unwrap_or(".");
            let owner = match a.opts.get("--key") {
                Some(k) => margin_verify::authorship::owner(&read_key(k)?),
                None => {
                    eprintln!("note: no --key, the receipt will be anonymous (no authorship claims possible)");
                    [0; 32]
                }
            };
            let ndjson = format!("{out}.export.ndjson");
            let input_path = format!("{out}.input.bin");
            export(project, module, &ndjson, claims)?;
            let input = prepare(env, &ndjson, &input_path, claims, owner, open_mode(&a))?;
            let j = check(&input)?;
            println!("{}", margin_verify::render_journal(&j)?);
            prove(&input, out, None)
        }
        "verify" => {
            let a = parse(rest, &["--checkers", "--envs", "--signers", "--threshold", "--claim"], &[])?;
            let v = verify(&a)?;
            println!(
                "VALID: checker {} ({}), environment {}\n\n{}",
                v.checker.name,
                v.checker.status,
                v.environment.name,
                margin_verify::render_journal(&v.journal)?
            );
            if let Some(c) = a.opts.get("--claim") {
                let claim: margin_verify::authorship::Authorship = serde_json::from_str(&std::fs::read_to_string(c)?)?;
                let scheme = margin_verify::authorship::verify(&v.journal, &claim)?;
                println!("AUTHORSHIP: valid claim by owner {} — note: {:?}", hex::encode(v.journal.owner), claim.note);
                if !scheme.post_quantum() {
                    println!("  (Ed25519 claim on a version {} receipt: not post-quantum, a quantum computer could forge it)", v.journal.version);
                }
            }
            Ok(())
        }
        "match" => {
            let a = parse(rest, &["--checkers", "--envs", "--signers", "--threshold"], &[])?;
            let [receipt, env, stmt, claims @ ..] = a.pos.as_slice() else { return usage() };
            if claims.is_empty() {
                return usage();
            }
            let (checkers, envs) = trust(&a)?;
            let v = margin_verify::verify_receipt(&std::fs::read(receipt)?, &checkers, &envs)?;
            eprintln!("receipt VALID: checker {}, environment {}", v.checker.name, v.environment.name);
            let mut arena = Arena::new();
            let env = eb::load_any_env(env, &mut arena)?;
            let stmt = eb::read_export(stmt, &mut arena)?;
            println!("{}", eb::match_journal(&v.journal, &env, &mut arena, stmt, claims)?);
            Ok(())
        }
        "claim" => {
            let a = parse(rest, &["--note"], &[])?;
            let [receipt, key] = a.pos.as_slice() else { return usage() };
            let receipt: risc0_zkvm::Receipt = bincode::deserialize(&std::fs::read(receipt)?)?;
            let journal = margin_journal::Journal::decode(&receipt.journal.bytes).map_err(|e| e.to_string())?;
            let note = a.opts.get("--note").cloned().unwrap_or_default();
            let claim = margin_verify::authorship::sign(&read_key(key)?, &journal, &note)?;
            println!("{}", serde_json::to_string_pretty(&claim)?);
            Ok(())
        }
        "image-id" => {
            println!("{}", image_id_hex());
            Ok(())
        }
        "demo" => match rest.as_slice() {
            [out] => prove(&demo_input(), out, None),
            _ => usage(),
        },
        _ => usage(),
    }
}

fn main() -> ExitCode {
    match run(std::env::args().skip(1).collect()) {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("error: {e}");
            let mut src = std::error::Error::source(&*e);
            while let Some(c) = src {
                eprintln!("  caused by: {c}");
                src = c.source();
            }
            ExitCode::FAILURE
        }
    }
}
