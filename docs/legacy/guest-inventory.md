# Guest inventory

What runs inside the zkVM, and so what a receipt's soundness depends on (roadmap
Phase 0.2). Measured on the 0.0.8 guest (image ID `2ef6210c…`), 2026-12-12. Re-measure
when the guest or its lockfile changes.

## Dependency graph vs. linked code

`cargo tree` of `zkvm/methods/guest` for the guest target lists 127 packages (including
proc macros). Most are pulled in by `risc0-zkvm` (verifier, circuits, Groth16 and
arkworks, keccak) and are not linked into the guest: after LTO the guest ELF contains code
from only these crates (by symbol size, largest first):

| Crate | Why it is there |
|---|---|
| `nanoda_lib` | the kernel |
| `core`, `alloc`, `std`, `compiler_builtins` | Rust runtime |
| `margin_canon`, `margin_checker`, `margin_guest`, `margin_kernel_nanoda`, `margin_journal` | ours |
| `num_bigint` | nanoda: natural-number literals |
| `serde`, `serde_json`, `zmij` | nanoda: its export-file parser (linked; since 0.0.9 the guest hands nanoda records directly and parses no JSON) |
| `hashbrown`, `indexmap` | ours and nanoda: maps |
| `risc0_zkvm`, `risc0_zkvm_platform`, `risc0_zkp` (digest type only) | guest API: I/O, `env::verify`, allocator, SHA-256 syscall |
| `anyhow`, `semver` | `risc0_zkvm` guest API internals |
| `rustc_demangle` | `std` panic messages |

No arkworks, Groth16, keccak or circuit code is linked. Reviewing the guest means
reviewing the crates in this table, at the versions in `zkvm/methods/guest/Cargo.lock`.
To reproduce: `nm -S -C` on the guest ELF
(`zkvm/target/riscv-guest/margin-methods/margin-guest/riscv32im-risc0-zkvm-elf/docker/margin-guest`),
grouped by crate prefix.

## `unsafe` in our code and the kernel

| Where | What | Invariant |
|---|---|---|
| `zkvm/methods/guest/src/main.rs` `main` | allocate the 256 MB checker stack | non-zero size, 16-byte alignment; never freed (the guest exits after `run`) |
| `zkvm/methods/guest/src/main.rs` `call_on_stack` | inline assembly: switch `sp` to the new stack, call `run`, restore `sp` | `top` is the 16-byte aligned end of a block owned by nothing else; `run` returns normally (a panic aborts the guest); `s2` is declared clobbered and holds the old `sp` |
| `crates/*`, `third_party/nanoda_lib` | none | — |

Dependencies with `unsafe` that are linked: `core`/`alloc`/`std`, `hashbrown`,
`indexmap`, `num_bigint`, `serde_json`, `risc0_zkvm_platform` (allocator, syscalls).

## Findings

1. **Stack overflow is not detected.** The checker stack is a heap block; below it is
   other memory, and the zkVM has no guard pages. Recursion deeper than 256 MB in nanoda
   would silently overwrite that memory instead of faulting, and a prover controls the
   input depth. The largest stack frame in the guest is 2,048 bytes and no function moves
   `sp` by a register amount, so a guard zone (for example 64 KB, filled with a pattern
   below the stack and checked before the journal is committed) detects any overflow:
   an overflowing stack must place frames, each saving `ra`, inside the zone. Present in
   releases up to 0.0.8 (0.0.8 revoked); **fixed in 0.0.9** (`zkvm/methods/guest/src/main.rs`).
2. **Local allocator patch** in `risc0-zkvm-platform` (roadmap Phase 0.1). **Removed in
   0.0.9**: the guest uses upstream's TLSF allocator.
3. **nanoda rejects some inputs by exiting.** Its parser calls `std::process::exit(2)` on
   unsupported input (for example unsafe or partial definitions) instead of returning an
   error. In the guest this halts with `Halted(2)`. That is safe: `Receipt::verify` and the
   guest's `env::verify` (assumed module receipts) both require `Halted(0)`. Still, the
   checker should reject partial definitions itself, as it does unsafe ones, so that the
   rejection is ours and explicit. **Done in 0.0.9** (`CheckError::PartialDecl`).
4. **The declared graph is far larger than the linked code.** A `cargo vet` policy should
   cover the linked crates first; the rest matter only through build scripts and proc
   macros (build-time code execution, covered by the reproducible Docker build).
