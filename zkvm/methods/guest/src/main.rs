//! The margin guest: check a Lean development and commit the public journal.

#![no_main]

use margin_checker::{run_profiled, ProverInput};
use risc0_zkvm::guest::env;

risc0_zkvm::guest::entry!(main);

#[cfg(not(any(feature = "kernel-nanoda", feature = "unsound-skip-typecheck")))]
compile_error!("select a kernel feature: `kernel-nanoda` or `unsound-skip-typecheck`");

#[cfg(all(feature = "kernel-nanoda", feature = "unsound-skip-typecheck"))]
compile_error!("select exactly one kernel feature");

/// Log the cycle count at a phase boundary (goes to the host's stdout; a few lines only).
fn mark(phase: &str) {
    env::log(&format!("[cycles {:>12}] {phase}", env::cycle_count()));
}

/// Stack for the checker. The zkVM's own stack is about 2 MB (below the program text), and
/// nanoda recurses deeper than that on large modules (grh-compact faulted at address 0).
/// Taken from the heap; the zkVM only pages in what is used, so the size costs nothing.
const STACK_BYTES: usize = 256 << 20;

fn main() {
    let layout = std::alloc::Layout::from_size_align(STACK_BYTES, 16).expect("stack layout");
    // SAFETY: non-zero size; the block is never freed (the guest exits after `run`).
    let base = unsafe { std::alloc::alloc(layout) };
    assert!(!base.is_null(), "no memory for the checker stack");
    // SAFETY: `top` is the 16-byte aligned end of a block owned by nothing else; `run`
    // returns normally (panics abort the guest), after which the old stack is restored.
    unsafe { call_on_stack(base.add(STACK_BYTES), run) };
}

/// Call `f` with the stack pointer set to `top`, then restore it.
#[cfg(target_arch = "riscv32")]
unsafe fn call_on_stack(top: *mut u8, f: extern "C" fn()) {
    core::arch::asm!(
        "mv s2, sp",
        "mv sp, {top}",
        "jalr {f}",
        "mv sp, s2",
        top = in(reg) top,
        f = in(reg) f,
        out("s2") _,
        clobber_abi("C"),
    );
}

#[cfg(not(target_arch = "riscv32"))]
unsafe fn call_on_stack(_top: *mut u8, f: extern "C" fn()) {
    f()
}

extern "C" fn run() {
    mark("start");
    // Raw framed read (length, then bytes): far cheaper than serde for a byte vector.
    let mut len: u32 = 0;
    env::read_slice(core::slice::from_mut(&mut len));
    let mut input = vec![0u8; len as usize];
    env::read_slice(&mut input);
    mark("read input");
    let input = ProverInput::decode(&input).expect("malformed prover input");
    mark("decoded input");

    #[cfg(feature = "kernel-nanoda")]
    let mut kernel = margin_kernel_nanoda::NanodaKernel { phase_hook: Some(mark), ..Default::default() };
    #[cfg(feature = "unsound-skip-typecheck")]
    let mut kernel = margin_checker::UncheckedKernel;

    // Assumed module receipts: `env::verify` records an assumption that the host must
    // resolve with a real receipt of `image_id` and this journal, or proving fails.
    let mut verify_dep = |image_id: &[u8; 32], journal: &[u8]| -> bool {
        env::verify(risc0_zkvm::sha::Digest::from(*image_id), journal).is_ok()
    };
    // A failed check panics: the prover gets no receipt.
    let result = run_profiled(&input, &mut kernel, &mark, &mut verify_dep).expect("check failed");
    mark("checker done");
    // Either the public journal (claims) or a module journal (module mode).
    env::commit_slice(&result.output.encode());
    mark("committed");
}
