//! Runs and proves a guest, given as bytes. Nothing here is trusted.
use risc0_zkvm::{default_executor, default_prover, ExecutorEnv, ProverOpts, Receipt};

/// `input` is what the guest reads, after its length.
fn env(input: &[u8], deps: &[Receipt]) -> Result<ExecutorEnv<'static>, String> {
    let mut env = ExecutorEnv::builder();
    // Segments of 2^19 cycles: a proof then needs less memory. A GPU is faster with more.
    let po2 = std::env::var("MARGIN_SEGMENT_PO2").ok().and_then(|v| v.parse().ok()).unwrap_or(19);
    env.segment_limit_po2(po2).write_slice(&[input.len() as u32]).write_slice(input);
    for d in deps {
        env.add_assumption(d.clone());
    }
    env.build().map_err(|e| e.to_string())
}

/// Run `guest` without a proof: its journal, and its cycles.
pub fn execute(guest: &[u8], input: &[u8], deps: &[Receipt]) -> Result<(Vec<u8>, u64), String> {
    let s = default_executor().execute(env(input, deps)?, guest).map_err(|e| format!("{e:#}"))?;
    Ok((s.journal.bytes.clone(), s.cycles()))
}

/// Prove a run of `guest`, given the receipts of its dependencies: a succinct receipt.
pub fn prove(guest: &[u8], input: &[u8], deps: &[Receipt]) -> Result<Receipt, String> {
    let p = default_prover().prove_with_opts(env(input, deps)?, guest, &ProverOpts::succinct());
    Ok(p.map_err(|e| format!("{e:#}"))?.receipt)
}
