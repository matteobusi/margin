//! The records route (third_party/nanoda-patches/0001) against the JSON route.
//!
//! nanoda sees the same records either way iff, for every record, its serde parse of the
//! JSON line equals the record built directly. `check_equivalent` checks exactly that, here
//! on what the checker actually hands the kernel. `examples/arena.rs equiv` does the same
//! on export files (the arena suite, Init, Mathlib).

use margin_canon::{Arena, Decl};
use margin_checker::{run, Kernel, KernelError, ProverInput};
use margin_kernel_nanoda::{records::check_equivalent, NanodaKernel};

struct Compare {
    inner: NanodaKernel,
    compared: usize,
}

impl Kernel for Compare {
    fn name(&self) -> &str {
        self.inner.name()
    }
    fn check(&mut self, arena: &Arena, env: &[&Decl], user: &[&Decl]) -> Result<(), KernelError> {
        let all: Vec<&Decl> = env.iter().chain(user).copied().collect();
        self.compared += check_equivalent(arena, &all).unwrap_or_else(|e| panic!("routes differ: {e}"));
        self.inner.check(arena, env, user)
    }
}

fn compare(bytes: &[u8]) -> (bool, usize) {
    let input = ProverInput::decode(bytes).unwrap();
    let mut k = Compare { inner: NanodaKernel::default(), compared: 0 };
    let ok = run(&input, &mut k).is_ok();
    (ok, k.compared)
}

#[test]
fn fixtures_same_records() {
    let (ok, n) = compare(include_bytes!("data/double_comm.input.bin"));
    assert!(ok && n > 1000, "double_comm: accepted {ok}, {n} records");
    let (ok, n) = compare(include_bytes!("data/bad_claim.input.bin"));
    assert!(!ok && n > 1000, "bad_claim: accepted {ok}, {n} records");
}
