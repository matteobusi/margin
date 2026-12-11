//! [`Kernel`] backed by nanoda_lib: unmodified upstream, in `third_party/nanoda_lib` (see
//! `third_party/NANODA.md`).
//!
//! The adapter uses only nanoda's public interface, exactly as nanoda's own binary does:
//! it writes the declarations as a lean4export file
//! ([`margin_canon::lean4export::write_ndjson`]), parses it with
//! [`nanoda_lib::parser::parse_export_file`] and checks the user declarations with
//! `ExportFile::check_declar`. The environment declarations are trusted (not checked).
//!
//! nanoda reports a type error by panicking (caught here and returned as an error) and
//! declines unsupported input (unsafe or partial declarations, `mdata`, duplicates) by
//! exiting with code 2. In the zkVM that halts the guest with a non-zero exit code, and
//! such a receipt never verifies (`Receipt::verify` and `env::verify` require `Halted(0)`).

use margin_canon::{Arena, Decl};
use margin_checker::{Kernel, KernelError};
use nanoda_lib::util::Config;
use std::panic::{catch_unwind, AssertUnwindSafe};

/// Name written to the journal.
pub const NAME: &str = "nanoda_lib 0.4.33 @ 7aa17cf";

/// Axioms are not filtered here: `margin-checker` enforces the axiom policy on claims.
/// Nat and String literal extensions match the official Lean kernel.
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

#[derive(Default)]
pub struct NanodaKernel {
    /// Optional profiling hook, called with a phase name at each phase boundary.
    pub phase_hook: Option<fn(&str)>,
}

impl NanodaKernel {
    fn mark(&self, phase: &str) {
        if let Some(h) = self.phase_hook {
            h(phase);
        }
    }
}

impl Kernel for NanodaKernel {
    fn name(&self) -> &str {
        NAME
    }

    fn check(&mut self, arena: &Arena, env: &[&Decl], user: &[&Decl]) -> Result<(), KernelError> {
        self.mark("kernel: start");
        let all: Vec<&Decl> = env.iter().chain(user).copied().collect();
        // nanoda flattens an inductive block into types, constructors and recursors,
        // in the same order as `Decl::defined_names`.
        let env_len: usize = env.iter().map(|d| d.defined_names().len()).sum();
        let user_len: usize = user.iter().map(|d| d.defined_names().len()).sum();
        let text = margin_canon::lean4export::write_ndjson(arena, &all).map_err(|e| KernelError(e.0))?;
        drop(all);
        self.mark("kernel: export written");

        let res = catch_unwind(AssertUnwindSafe(|| -> Result<(), String> {
            let config: Config = serde_json::from_str(CONFIG).map_err(|e| e.to_string())?;
            let (export, skipped) =
                nanoda_lib::parser::parse_export_file(text.as_bytes(), config).map_err(|e| e.to_string())?;
            self.mark("kernel: nanoda parsed");
            if !skipped.is_empty() {
                return Err(format!("nanoda skipped declarations: {skipped:?}"));
            }
            if export.declars.len() != env_len + user_len {
                return Err(format!(
                    "declaration count mismatch: nanoda has {}, expected {}",
                    export.declars.len(),
                    env_len + user_len
                ));
            }
            for (_, d) in export.declars.iter().skip(env_len) {
                export.check_declar(d);
            }
            self.mark("kernel: nanoda checked");
            Ok(())
        }));
        match res {
            Ok(r) => r.map_err(KernelError),
            Err(p) => Err(KernelError(panic_message(&p))),
        }
    }
}

fn panic_message(p: &Box<dyn std::any::Any + Send>) -> String {
    if let Some(s) = p.downcast_ref::<&str>() {
        format!("type error: {s}")
    } else if let Some(s) = p.downcast_ref::<String>() {
        format!("type error: {s}")
    } else {
        "type error (no message)".into()
    }
}
