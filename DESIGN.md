# Design

> Status: pre-alpha, version 2 of this document (draft, 2026-12-14). The checker is not
> formally verified.

## Goal

Prove that Lean kernels accept a Lean 4 development, without showing the proofs.

- The prover runs the `margin` CLI (or `prove.sh`) on their own machine, or on a GPU
  cluster for large developments. The result is a receipt.
- The receipt shows the claimed theorem statements and the definitions they use. It
  hides the proofs.
- Anyone verifies a receipt: in the browser, with the CLI, or with the library. The
  browser verifies only; it does not prove.

## Principles

| Principle | Consequence |
|---|---|
| Nothing is trusted unless it is named exactly | every trusted component has a content hash or commit in a structured field; policies are allow-lists of exact IDs |
| The verifier decides what to trust | the journal records facts (kernels, owner, axioms); the verifier's policy accepts or refuses them |
| Never take a trust decision from the prover | image IDs and environment roots come from signed trust lists, never from the receipt |
| No local patches inside what a kernel's assurance covers | patches only at input boundaries, checked by CI, hashed into the kernel ID |
| Post-quantum | STARK receipts only (no Groth16 wrap), SHA-256, ML-DSA-87 |
| Proofs stay with the owners who share them | the prover's machines (including their cluster) see the proofs; another owner sees them only if it builds on the module (`docs/protocol.md`, "Authorship") |
| One kind of journal, one rule set | a final receipt is a module run with a public interface |

## Map

| Topic | Document |
|---|---|
| Protocol: parties, run, journal v4, verification, properties, model | [docs/protocol.md](docs/protocol.md) |
| Kernels: nanoda, con-ron, later con-leche and lean4lean | [docs/kernels.md](docs/kernels.md) |
| Trusted core, verification route, input path | [docs/trusted-core.md](docs/trusted-core.md) |
| Trust lists, format 2, kernel policy, implicit trust | [docs/trust-lists-v2.md](docs/trust-lists-v2.md) |
| Large developments: modules, composition, clusters | [docs/composition.md](docs/composition.md), [docs/cluster.md](docs/cluster.md) |
| Security notes and assumptions | [docs/security.md](docs/security.md) |
| Road to production | [docs/roadmap.md](docs/roadmap.md) |
| Normative formats (current release) | [spec/](spec/) |

The drafts above describe the next design (journal v4). `spec/` describes what releases
up to 0.0.9 implement (journal v3); it is updated as the drafts are implemented.

## Components

| Path | Component | Runs in |
|---|---|---|
| `crates/canon` | Canonical encoding (CE), hashes, Merkle trees | WASM, RISC-V, native |
| `crates/journal` | Journal format | WASM, RISC-V, native |
| `crates/checker` | Openings, policy, statement cone, kernel interface | RISC-V, native |
| `crates/kernel-nanoda` | Adapter for nanoda_lib (one parser-only patch) | RISC-V, native |
| `crates/verify`, `crates/verify-wasm` | Receipt verifier: library, CLI, browser bindings | native, WASM |
| `crates/envbuild` | Environments, prepare, pre-check, statement matching | native |
| `zkvm/methods/guest` | RISC Zero guest | zkVM |
| `zkvm/host` | The `margin` CLI | native |
| `web/` | Website and browser verifier | browser |

Planned (`docs/trusted-core.md`): one verified crate, `margin-core`, with the trusted
parts of `canon`, `journal`, `checker` and `verify`; a con-ron adapter.

## Prior work

- zkPi (Laufer, Ozdemir, Boneh, CCS 2024): a custom zkSNARK for Lean proofs, partial
  coverage. Margin runs complete kernels in a general zkVM instead.
- External Lean kernels: nanoda, lean4lean, con-leche, con-ron
  (<https://lean-lang.org/doc/reference/latest/External-Kernels/>).
