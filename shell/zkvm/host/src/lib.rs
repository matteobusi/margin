//! Runs and proves the guest. Nothing here is trusted.
use margin_guest_methods::{MARGIN_GUEST_ELF, MARGIN_GUEST_ID, MARGIN_TINY_ELF};
use margin_run::RunInput;
use risc0_zkvm::{default_executor, default_prover, ExecutorEnv, ProverOpts, Receipt};

/// The image ID, as a journal has it.
pub fn image() -> [u8; 32] {
    risc0_zkvm::sha::Digest::from(MARGIN_GUEST_ID).into()
}

fn env(input: &RunInput, deps: &[Receipt]) -> Result<ExecutorEnv<'static>, String> {
    let bytes = postcard::to_allocvec(input).map_err(|e| e.to_string())?;
    let mut env = ExecutorEnv::builder();
    // Segments of 2^19 cycles: a proof then needs less memory. A GPU is faster with more.
    let po2 = std::env::var("MARGIN_SEGMENT_PO2").ok().and_then(|v| v.parse().ok()).unwrap_or(19);
    env.segment_limit_po2(po2).write_slice(&[bytes.len() as u32]).write_slice(&bytes);
    for d in deps {
        env.add_assumption(d.clone());
    }
    env.build().map_err(|e| e.to_string())
}

/// Run the guest without a proof: its journal, and its cycles.
pub fn execute(input: &RunInput, deps: &[Receipt]) -> Result<(Vec<u8>, u64), String> {
    let s = default_executor().execute(env(input, deps)?, MARGIN_GUEST_ELF).map_err(|e| format!("{e:#}"))?;
    Ok((s.journal.bytes.clone(), s.cycles()))
}

/// Prove a run, given the receipts of its dependencies: a succinct receipt.
pub fn prove(input: &RunInput, deps: &[Receipt]) -> Result<Receipt, String> {
    let p = default_prover().prove_with_opts(env(input, deps)?, MARGIN_GUEST_ELF, &ProverOpts::succinct());
    Ok(p.map_err(|e| format!("{e:#}"))?.receipt)
}

/// Prove `tiny`, a guest that does nothing. This shows that the library and `r0vm` agree on the
/// verifier's parameters: a proof with other versions fails only at its end.
pub fn prove_tiny() -> Result<Receipt, String> {
    let env = ExecutorEnv::builder().build().map_err(|e| e.to_string())?;
    let p = default_prover().prove_with_opts(env, MARGIN_TINY_ELF, &ProverOpts::succinct());
    Ok(p.map_err(|e| format!("{e:#}"))?.receipt)
}
