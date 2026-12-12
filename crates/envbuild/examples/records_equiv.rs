//! `records_equiv <env.cache | export.ndjson>`: run nanoda's records-route equivalence
//! check (`margin_kernel_nanoda::records::check_equivalent`, third_party/NANODA.md) on
//! every declaration of an environment, for example Init or Mathlib.

fn main() {
    let path = std::env::args().nth(1).expect("usage: records_equiv <env.cache | export.ndjson>");
    let mut arena = margin_canon::Arena::new();
    let env = margin_envbuild::load_any_env(&path, &mut arena).unwrap_or_else(|e| panic!("{e}"));
    let all: Vec<&margin_canon::Decl> = env.decls.iter().collect();
    let t = std::time::Instant::now();
    match margin_kernel_nanoda::records::check_equivalent(&arena, &all) {
        Ok(n) => println!("{path}: {} declarations, {n} records: same ({:.1?})", all.len(), t.elapsed()),
        Err(e) => {
            eprintln!("{path}: DIFFERENT: {e}");
            std::process::exit(3);
        }
    }
}
