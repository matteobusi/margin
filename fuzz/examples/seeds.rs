//! Write seed corpora from the real test inputs:  cargo +nightly run --example seeds
use margin_checker::{run, Opening, Output, ProverInput, UncheckedKernel};
use std::path::Path;

fn put(target: &str, name: &str, bytes: &[u8]) {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("corpus").join(target);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join(name), bytes).unwrap();
}

fn main() {
    let data = Path::new(env!("CARGO_MANIFEST_DIR")).join("../crates/kernel-nanoda/tests/data");
    for file in ["double_comm.input.bin", "bad_claim.input.bin"] {
        let bytes = std::fs::read(data.join(file)).unwrap();
        put("prover_input", file, &bytes);
        let input = ProverInput::decode(&bytes).unwrap();
        for (i, d) in input.user_decls.iter().enumerate() {
            for t in ["decl", "ndjson_roundtrip"] {
                put(t, &format!("{file}.user{i}"), d);
            }
        }
        for (i, e) in input.env_decls.iter().enumerate().step_by(7) {
            let b = match &e.opening {
                Opening::Full { bytes, .. } => bytes,
                Opening::Header { header, .. } => header,
            };
            for t in ["decl", "ndjson_roundtrip"] {
                put(t, &format!("{file}.env{i}"), b);
            }
        }
        if let Ok(r) = run(&input, &mut UncheckedKernel) {
            if let Output::Final(j) = r.output {
                put("journal", file, &j.encode());
            }
        }
    }
}
