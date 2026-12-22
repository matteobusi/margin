//! Runs and proves Margin's guest. Nothing here is trusted.
use margin_guest_methods::{MARGIN_GUEST_ELF, MARGIN_GUEST_ID, MARGIN_TINY_ELF};
use margin_run::RunInput;
use risc0_zkvm::Receipt;

/// The image ID, as a journal has it.
pub fn image() -> [u8; 32] {
    risc0_zkvm::sha::Digest::from(MARGIN_GUEST_ID).into()
}

/// The input as the guest reads it: what `margin-prove` takes.
pub fn input_bytes(input: &RunInput) -> Result<Vec<u8>, String> {
    postcard::to_allocvec(input).map_err(|e| e.to_string())
}

/// Run the guest without a proof: its journal, and its cycles.
pub fn execute(input: &RunInput, deps: &[Receipt]) -> Result<(Vec<u8>, u64), String> {
    margin_prove::execute(MARGIN_GUEST_ELF, &input_bytes(input)?, deps)
}

/// Prove a run, given the receipts of its dependencies: a succinct receipt.
pub fn prove(input: &RunInput, deps: &[Receipt]) -> Result<Receipt, String> {
    margin_prove::prove(MARGIN_GUEST_ELF, &input_bytes(input)?, deps)
}

/// Prove `tiny`, a guest that does nothing. This shows that the library and `r0vm` agree on the
/// verifier's parameters: a proof with other versions fails only at its end.
pub fn prove_tiny() -> Result<Receipt, String> {
    margin_prove::prove(MARGIN_TINY_ELF, &[], &[])
}
