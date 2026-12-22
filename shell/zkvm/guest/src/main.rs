//! The zkVM program: it reads the input of a run, and commits the journal that
//! `margin_run::run` gives, if it gives one.
#![no_main]
use margin_run::{run, RunInput};
use risc0_zkvm::guest::env;
use std::alloc::{alloc, Layout};
use std::sync::OnceLock;

risc0_zkvm::guest::entry!(main);

/// The zkVM's own stack is about 2 MB, and nanoda recurses deeper. So the run has a stack
/// from the heap. (Only the pages that are used cost cycles.)
const STACK_BYTES: usize = 256 << 20;

/// The zkVM has no guard pages: an overflow of the stack would write to the memory below it.
/// So the words below the stack hold a pattern, which must be there when the run ends. Each
/// frame that calls saves its return address, which is never the pattern, at its top. So an
/// overflow writes to the zone, if a frame and the frame of a function that calls nothing are
/// together smaller than it. `check-frames.py` checks this for the two largest frames.
const GUARD_BYTES: usize = 128 << 10;
const GUARD_WORD: u32 = 0xA5C3_5A3C;

static JOURNAL: OnceLock<Vec<u8>> = OnceLock::new();

fn main() {
    let layout = Layout::from_size_align(GUARD_BYTES + STACK_BYTES, 16).unwrap();
    // SAFETY: the size is not zero. The block is never freed.
    let base = unsafe { alloc(layout) };
    assert!(!base.is_null(), "no memory for the stack");
    let guard = base.cast::<u32>();
    for i in 0..GUARD_BYTES / 4 {
        // SAFETY: in the block, and aligned. No reference to the zone exists.
        unsafe { guard.add(i).write_volatile(GUARD_WORD) };
    }
    // SAFETY: the address is the aligned end of a block that nothing else uses, and
    // `checked` returns or stops the guest.
    unsafe { on_stack(base.add(GUARD_BYTES + STACK_BYTES), checked) };
    // SAFETY: as above.
    let intact = (0..GUARD_BYTES / 4).all(|i| unsafe { guard.add(i).read_volatile() } == GUARD_WORD);
    assert!(intact, "stack overflow");
    env::commit_slice(JOURNAL.get().unwrap());
}

/// Call `f` with the stack pointer at `top`.
///
/// # Safety
/// `top` must be the 16-byte aligned end of memory that is `f`'s alone.
unsafe fn on_stack(top: *mut u8, f: extern "C" fn()) {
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

extern "C" fn checked() {
    let mut len = [0u32];
    env::read_slice(&mut len);
    let mut bytes = vec![0u8; len[0] as usize];
    env::read_slice(&mut bytes);
    let input: RunInput = postcard::from_bytes(&bytes).expect("not an input");
    env::log(&format!("input read: {} cycles", env::cycle_count()));
    // `env::verify` makes the receipt an assumption of this run's receipt, which verifies
    // only when a receipt of that image and journal resolves it.
    let verified = |image: &[u8; 32], journal: &[u8]| env::verify(*image, journal).is_ok();
    // A panic stops the guest: no journal, no receipt.
    let journal = run(input, verified).expect("refused");
    env::log(&format!("run checked: {} cycles", env::cycle_count()));
    JOURNAL.set(journal).unwrap();
}
