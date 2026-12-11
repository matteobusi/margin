//! Any byte string: the input decoder and the checker (without the kernel) never panic,
//! and a decoded input re-encodes to the same bytes.
#![no_main]
use libfuzzer_sys::fuzz_target;
use margin_checker::{run, ProverInput, UncheckedKernel};

fuzz_target!(|data: &[u8]| {
    if let Ok(input) = ProverInput::decode(data) {
        assert_eq!(input.encode(), data, "prover input encoding is not canonical");
        let _ = run(&input, &mut UncheckedKernel);
    }
});
