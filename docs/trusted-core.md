# Trusted core and verification route (draft for DESIGN.md v2)

Status: draft, 2026-12-21. The checks of the guest and of the verifier are written and proved
(`core/` on branch `phase2/core`, `core/README.md`). The other parts are not written.

## Decisions

| Decision | Why |
|---|---|
| Route for Margin's own code: Rust → Charon/Aeneas → Lean, for now | con-ron shows the route works at scale; it keeps the Rust guest, the adapters and the cycle tuning |
| Lean-first stays the long-term preference | what is proved is what runs; spec, model and code in one language; con-leche in the guest |
| The Lean-in-the-guest spike (roadmap Phase 2.3) runs later, to enable con-leche and lean4lean, and to revisit the route | the Lean runtime on riscv32 (single thread, no GMP, no libuv) is untested |
| The trusted core has a route-independent interface: input bytes in, journal out; kernels behind one narrow interface | a later move to Lean-first replaces the core, not its callers |
| One verified crate, `margin-core`: `no_std`, no dependencies. Hashes, syntax, kernels and signatures come through one trait, `Host` | one boundary for review, extraction and proofs; the proof does not depend on the draft of CE |
| The core checks; it does not compute. The prover proposes the journal, the interface and the cone | less trusted code, and shorter proofs |
| The core refines layer 2 of the model, not layer 3 | layer 3 computes what the core checks |
| The verifier's acceptance logic is in `margin-core` from the start | the verifier is trusted (roadmap T6) |
| Overflow checks on in the release guest | Aeneas models arithmetic as checked: a panic (no receipt) where the model fails keeps the proofs about the binary |
| con-ron's conventions: a lint for the Aeneas subset, lists instead of `hashbrown`, generics instead of trait objects (small closures are allowed) | Aeneas handles a subset of safe Rust |

## Contents of `margin-core`

Done, with a proof: Merkle paths and absence proofs, the axiom policy, the interface, the
checks of `kernels`, `uses` and `owner`, the approvals (the signature check is in `Host`),
and the verifier's rules. To do: the decoder, the encodings and the hashes.

The plan for the full crate:

- the canonical decoder (CE);
- Merkle multi-proof verification and openings (environment, dependencies);
- the axiom policy (`ax(d) ⊆ Ax`) and the kernel contract (`docs/protocol.md`);
- the interface (cone) and its root;
- the journal (`Formats/Journal.lean`): encoding, and the guest's computation of `kernels`, `uses` and `owner`;
- the owner's approval: the ML-DSA-87 check (or a narrow interface to it);
- the calls to the kernels, through a generic interface;
- the verifier's rules: journal decoding and acceptance (`docs/protocol.md`, "Verification").

Outside, reviewed and tested but not verified: the kernel adapters (glue), the guest's
entry point and stack switch, profiling hooks, `envbuild`, the host CLI, the web app.

## Gaps that stay trusted

- Charon/Aeneas's model of Rust and of the parts of `core`/`alloc` it uses;
- rustc and LLVM (mitigated by reproducible builds);
- the allocator and the guest's `unsafe` stack switch (`docs/guest-inventory.md`);
- the ML-DSA-87 implementation, if it stays outside the verified crate.

## Input path

```
CE bytes ─decode→ terms ─┬─ records builder ─→ nanoda's parser (parser-only patch) → nanoda
                         └─ NDJSON writer ────→ con-ron's parser (proved)           → con-ron
```

What each kernel parses must equal `decode(CE)`.

| Decision | Why |
|---|---|
| CE stays the only committed format (leaves, journal) | it is canonical per declaration; lean4export NDJSON is not (indices are shared across the file) |
| con-ron is fed NDJSON through its own proved parser; the NDJSON writer is in `margin-core`, with a round-trip theorem: con-leche's parser on the writer's output gives `decode(CE)` | keeps con-ron's theorem and composes with it (both in Lean) |
| nanoda keeps the records builder, tested against the JSON route (`check_equivalent`) | nanoda has no proof to protect |
| The prover supplies the order of the user declarations; `margin-core` checks only that it is a permutation (the context's order is checked: `envClosed`, `openedClosed`) | for user declarations a wrong order can only make a kernel reject (K6: kernels check their scope); kernels trust the context's order, so it is a guest check; removes the guest's dependency sort (58 % of the writer's cycles in the spike) |
