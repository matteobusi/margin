# Trusted upstreams

Every upstream that a receipt's soundness, or a verifier's verdict, depends on. Each one is
pinned to an exact version. A pin moves only for a soundness or security fix, or for a
change Margin needs (`docs/legacy/roadmap.md`, Phase 0.7). Moving a pin needs a reviewed diff
between the two versions and passing tests; record the move in the log below.

The pins are also in machine-readable form in `upstreams.json`. `scripts/check-upstreams.py`
checks that every lockfile uses exactly those versions and that each git pin appears where it
is pinned (CI runs it). `--advisories` fails if a security advisory affects a pin: CI runs it every day, and GitHub
sends a mail when it fails. `--triage` lists what upstream published since each pin, for review.
The pins are those of the code in `shell/`. The legacy code (`crates/`, `zkvm/`) stays at RISC Zero 3.1.0, which has
known flaws: do not use it.
`scripts/check-nanoda.sh` checks that `third_party/nanoda_lib` is its pin plus the parser-only patches in `third_party/nanoda-patches`.

## Pins

| Upstream | Role | Pin | Where it is pinned | Source |
|---|---|---|---|---|
| nanoda_lib | kernel (guest) | `7aa17cf6d5aca6a298db935f5a317076db2d1e25` | `third_party/NANODA.md`, `third_party/nanoda_lib` (pin + `nanoda-patches`, `src/parser.rs` only) | https://github.com/ammkrn/nanoda_lib |
| risc0-zkvm | guest runtime, prover, verifier | `3.2.0` | the lockfiles in `shell/` | https://github.com/risc0/risc0 |
| risc0-zkvm-platform | guest runtime (syscalls, heap) | `2.2.3`, unpatched | `shell/zkvm/guest/Cargo.lock` | https://github.com/risc0/risc0 |
| risc0-embedded-alloc, rlsf | guest allocator (TLSF) | `0.7.0`, `0.2.3` | `shell/zkvm/guest/Cargo.lock` | https://github.com/risc0/risc0, https://github.com/yvt/rlsf |
| risc0-circuit-rv32im, -recursion, -keccak | circuits (verifier) | `4.2.0` | lockfiles | https://github.com/risc0/risc0 |
| risc0-groth16 | unused (no such receipt is accepted), but its parameters are in RISC Zero's verifier | `3.0.7` | lockfiles | https://github.com/risc0/risc0 |
| risc0-zkp, risc0-core, risc0-binfmt | STARK verifier, field, image ID | `3.0.6`, `3.0.2`, `3.0.6` | lockfiles | https://github.com/risc0/risc0 |
| sha2 (RISC Zero fork) | SHA-256 in the guest (accelerated) | tag `sha2-v0.10.9-risczero.0` (`8631fab`) | `shell/zkvm/guest/Cargo.toml`, `Cargo.lock` | https://github.com/risc0/RustCrypto-hashes |
| sha2 | SHA-256 outside the guest (verifier, envbuild) | `0.10.9` | `Cargo.lock` | https://github.com/RustCrypto/hashes |
| hashbrown | hash maps in the guest | `0.15.5` (ours), `0.17.2` (transitive) | lockfiles | https://github.com/rust-lang/hashbrown |
| serde_json | nanoda's export parser (guest); the lists (verifier) | `1.0.157` | lockfiles | https://github.com/serde-rs/json |
| ml-dsa | signatures of owners (guest) and of lists (verifier) | `0.1.2` | lockfiles | https://github.com/RustCrypto/signatures |
| postcard, bincode | read the receipt's file and the guest's input | `1.2.0`, `1.3.3` | lockfiles | https://github.com/jamesmunns/postcard, https://github.com/bincode-org/bincode |
| risc0 guest toolchain | compiles the guest | rzup `rust 1.97.0`, `cargo-risczero 3.2.0`, `r0vm 3.2.0`; reproducible builds in RISC Zero's pinned Docker image | `rzup`; image ID | https://github.com/risc0/risc0 |
| Lean toolchains | build the environments; their `leanexport` writes the exports | per environment in `shell/verifier/release/pinned.json` | `pinned.json` | https://github.com/leanprover/lean4 |
| lean4export (deprecated) | writes exports for toolchains before v4.35.0 only (Mathlib 8f9d9cf, Lean v4.28.0) | `df81913eee5519d5a88ae5b0fd701b5298cc29ab` | `docs/legacy/environments.md` (legacy only) | https://github.com/leanprover/lean4export |

## Log

Newest first. Class: **soundness** (a false theorem could be accepted, or a true one
mis-stated), **security** (other vulnerabilities), **needed** (a change Margin needs), or
**none**. Only the first three move a pin.

| Date | Upstream | From → to | Class | Notes |
|---|---|---|---|---|
| 2026-12-27 | risc0 | 3.1.0 → 3.2.0 (circuits 4.1.0 → 4.2.0, groth16 3.0.6 → 3.0.7) | soundness | GHSA-2hwm-f3w3-mqh4: a prover could make receipts for false statements, of any kind. Two of the three flaws (rv32im, recursion) concern Margin. Upstream published the fix on 2026-12-15, and `v0.1.0-preview.3` came out on 2026-12-24 without it: the advisory was only in RISC Zero's repository, not in the database that `--triage` read, and the pins here were still those of the legacy code. Now the check reads both, every day. Reviewed: the hand-written changes to the crates that Margin uses, which only add checks (size of a succinct seal, depth of the proof of a control ID, cycles of keccak); the circuits are generated and were not reviewed. The control root is new, so no older receipt verifies. |
| 2026-12-12 | lean4export → `leanexport` (Lean core) | `df81913` → the toolchain's own `leanexport` (Lean ≥ v4.35.0) | needed | Environments and projects are now exported with `leanexport` (`margin export`, `prove.sh`, `envs.json`, `docs/legacy/environments.md`). Byte-identical exports: `Init` on v4.36.0 (SHA-256 `93b61a43…`) and Mathlib 5d3d31c on v4.37.0-rc1 (`ddadab28…`), so every published `env_root` is unchanged. The writer is the same in v4.35.0–v4.37.0-rc1; its one change from `df81913` is that `partial` declarations (Lean's internal `_unsafe_rec` code) are no longer skipped. No kernel term reaches them, and the checker rejects them from 0.0.9 on. lean4export `df81913` stays only for the v4.28.0 environment. |
| 2026-12-12 | lean4export | `df81913` (no move yet) | needed | Upstream deprecated the standalone exporter: merged into Lean core as of v4.35.0, and only the core exporter gets further security fixes. Moved (see the entry above): move environment export (`docs/legacy/environments.md`, `prove.sh`, `envs.json`) to the core exporter for Lean ≥ v4.35.0 and check that `env_root` is unchanged. |
| 2026-12-12 | ml-dsa | 0.1.2 (no move) | none | 0.1.3 fixes a timing side channel in key generation and signing on Arm Cortex-M3 only. Margin signs on x86-64 and arm64. |
| 2026-12-12 | serde_json | 1.0.154 (no move) | none | 1.0.155–157: `RawValue` validation and nesting, arbitrary-precision numbers, an error message. nanoda parses with `Value` and typed structs, without those features, and in the guest it only reads JSON that the guest itself wrote. |
| 2026-12-12 | sha2, ed25519-dalek, risc0 | (no move) | none | sha2 0.11 and ed25519-dalek 3.0 are new major versions; risc0 5.0.0-rc.1 is a release candidate. No fixes for the pinned lines. |
| 2026-12-11 | nanoda_lib | vendored, patched `0da9f98` → `7aa17cf` (unmodified) | soundness | #93 (rejects unsafe and partial declarations), #98 (nested-inductive constructor shadowing). Releases 0.0.1–0.0.7 revoked. |
