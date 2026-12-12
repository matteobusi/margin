//! Differential testing on Lean Kernel Arena tests (roadmap Phase 0.6).
//!
//!   arena direct <test.ndjson>   nanoda on the file as given (nanoda's own path)
//!   arena margin <test.ndjson>   Margin's path: lean4export reader -> canonical form
//!                                (encoded and decoded) -> nanoda records -> nanoda,
//!                                every declaration checked
//!   arena equiv  <test.ndjson>   the records route against the JSON route
//!                                (`records::check_equivalent`); exit 0 if equal, 3 if not
//!
//! Exit status: 0 accepted, 1 rejected by the kernel, 2 declined by nanoda (its own
//! `exit(2)`), 4 rejected by Margin's reader or canonical form. `scripts/arena.sh` runs
//! every test both ways and compares with the arena's expected verdict.

use margin_canon::lean4export::read_ndjson;
use margin_canon::{decode_decl, encode_decl, Arena, Decl};
use margin_checker::Kernel;
use margin_kernel_nanoda::NanodaKernel;
use std::panic::{catch_unwind, AssertUnwindSafe};

const CONFIG: &str = r#"{
    "use_stdin": true,
    "unsafe_permit_all_axioms": true,
    "unpermitted_axiom_hard_error": false,
    "nat_extension": true,
    "string_extension": true,
    "num_threads": 1,
    "print_success_message": false,
    "print_axioms": false
}"#;

fn direct(text: &str) -> i32 {
    let r = catch_unwind(AssertUnwindSafe(|| -> Result<(), String> {
        let config = serde_json::from_str(CONFIG).map_err(|e| e.to_string())?;
        let (export, skipped) =
            nanoda_lib::parser::parse_export_file(text.as_bytes(), config).map_err(|e| e.to_string())?;
        if !skipped.is_empty() {
            return Err(format!("skipped {skipped:?}"));
        }
        for (_, d) in export.declars.iter() {
            export.check_declar(d);
        }
        Ok(())
    }));
    match r {
        Ok(Ok(())) => 0,
        Ok(Err(e)) => {
            eprintln!("rejected: {e}");
            1
        }
        Err(_) => 1,
    }
}

fn canon(text: &str) -> Result<(Arena, Vec<Decl>), i32> {
    let mut arena = Arena::new();
    let decls = match read_ndjson(text, &mut arena) {
        Ok(d) => d,
        Err(e) => {
            eprintln!("margin reader: {}", e.0);
            return Err(4);
        }
    };
    // Through the canonical form, as in the guest: encode, then decode strictly.
    let mut ce = Arena::new();
    let mut canon: Vec<Decl> = Vec::with_capacity(decls.len());
    for d in &decls {
        let bytes = encode_decl(&arena, d);
        match decode_decl(&bytes, &mut ce) {
            Ok(d) => canon.push(d),
            Err(e) => {
                eprintln!("canonical form: {e:?}");
                return Err(4);
            }
        }
    }
    Ok((ce, canon))
}

fn equiv(text: &str) -> i32 {
    let (ce, canon) = match canon(text) {
        Ok(x) => x,
        Err(c) => return c,
    };
    let all: Vec<&Decl> = canon.iter().collect();
    match margin_kernel_nanoda::records::check_equivalent(&ce, &all) {
        Ok(n) => {
            println!("{} declarations, {n} records: same", all.len());
            0
        }
        Err(e) => {
            eprintln!("DIFFERENT: {e}");
            3
        }
    }
}

fn margin(text: &str) -> i32 {
    let (ce, canon) = match canon(text) {
        Ok(x) => x,
        Err(c) => return c,
    };
    let all: Vec<&Decl> = canon.iter().collect();
    match NanodaKernel::default().check(&ce, &[], &all) {
        Ok(()) => 0,
        Err(e) => {
            eprintln!("rejected: {}", e.0);
            1
        }
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let [_, mode, file] = &args[..] else {
        eprintln!("usage: arena direct|margin|equiv <test.ndjson>");
        std::process::exit(64);
    };
    let text = std::fs::read_to_string(file).expect("read test");
    let mode = mode.clone();
    // The arena runs nanoda with a 256 MiB stack; some tests recurse deeply.
    let code = std::thread::Builder::new()
        .stack_size(256 << 20)
        .spawn(move || match mode.as_str() {
            "direct" => direct(&text),
            "equiv" => equiv(&text),
            _ => margin(&text),
        })
        .unwrap()
        .join()
        .unwrap_or(1);
    std::process::exit(code);
}
