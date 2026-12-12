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

/// Guard zone below the checker stack. The zkVM has no guard pages, so a stack overflow
/// would silently overwrite the memory below the stack. The zone is filled with a pattern
/// and checked before the journal is committed: any overflow must write into it, because
/// every stack frame in the guest is at most 2 KB (largest `addi sp, sp, -N` is 2,048;
/// no function moves `sp` by a register amount) and each non-leaf frame saves `ra`, a
/// code address, which never equals the pattern. Re-check the frame bound when the
/// toolchain changes (docs/guest-inventory.md).
const GUARD_BYTES: usize = 64 << 10;
const GUARD_WORD: u32 = 0xA5C3_5A3C;

/// The journal, set by `run` and committed by `main` after the guard check.
static OUTPUT: std::sync::OnceLock<Vec<u8>> = std::sync::OnceLock::new();

fn main() {
    let layout = std::alloc::Layout::from_size_align(GUARD_BYTES + STACK_BYTES, 16).expect("stack layout");
    // SAFETY: non-zero size; the block is never freed (the guest exits after `run`).
    let base = unsafe { std::alloc::alloc(layout) };
    assert!(!base.is_null(), "no memory for the checker stack");
    // The first GUARD_BYTES of the block: raw pointers and volatile accesses only (no
    // reference), because an overflowing stack may write there.
    let guard = base.cast::<u32>();
    for i in 0..GUARD_BYTES / 4 {
        // SAFETY: in bounds of the block, 4-byte aligned (the block is 16-byte aligned).
        unsafe { guard.add(i).write_volatile(GUARD_WORD) };
    }
    // SAFETY: `top` is the 16-byte aligned end of a block owned by nothing else; `run`
    // returns normally (panics abort the guest), after which the old stack is restored.
    unsafe { call_on_stack(base.add(GUARD_BYTES + STACK_BYTES), run) };
    // SAFETY: as above.
    let intact = (0..GUARD_BYTES / 4).all(|i| unsafe { guard.add(i).read_volatile() } == GUARD_WORD);
    assert!(intact, "checker stack overflow");
    let output = OUTPUT.get().expect("checker produced no output");
    env::commit_slice(output);
    mark("committed");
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
    // Either the public journal (claims) or a module journal (module mode). Committed by
    // `main`, after the stack guard check.
    OUTPUT.set(result.output.encode()).expect("output set once");
}
