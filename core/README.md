# margin-core

The code of Margin that decides, in Rust, with a machine-checked proof that it keeps the
guarantees of the protocol model (`../model`).

- `guest::check` decides whether a run may commit a journal.
- `verifier::verify` decides whether a verifier accepts a receipt.

Both only *check*: the prover proposes everything, the journal included. The crate has no
dependency and no `unsafe`.

## What is proved

`core` (`lean/MarginCore/Refinement.lean`): this code is a `Refinement` of layer 1 of the
model. So the model's P1–P8 (soundness, truth, approval, attribution, completeness, zero
knowledge, hiding, composition) hold for it, for every execution, attacker included.
`core_shown_true` is what a reader gets: if `verify` accepts, the statements shown are
true.

## What to read

1. Layer 1 of the model, and `margin_fills` (`../model/README.md`, "How to check it").
2. `lean/MarginCore/Refinement.lean`: `core`, and `core_fills`, which says what the words
   of layer 1 mean here.
3. `lean/MarginCore/Host.lean`: `Correct` and `Says`, all that is assumed of the code
   around the core.
4. `lean/MarginCore/Reading.lean`: `coreGuest`, `CoreAccepts`, `CoreAdmits` (these call
   the Rust functions) and `params`.
5. The output of `cd lean && lake env lean Axioms.lean`: only Lean's standard axioms.

The Rust code need not be read to believe the guarantees; nor `Proofs/`, nor
`Extracted.lean` (Aeneas's output).

## What is assumed

Besides the assumptions of the model (A1–A3, A5–A8):

| Assumption | Where |
|---|---|
| The functions of `Host` (syntax, hashes, comparisons), **if they return**, return what they should. Failing is always safe | `Correct` |
| The host takes as verified only receipts and signatures that are there | `Says` |
| The hash has no collision among the inputs that were hashed (A5) | `correct_of_computes`, in `Hashing.lean` |
| Good images run `guest::check`, and commit its journal only if it passes (A4) | `coreGuest` |
| Aeneas's translation is faithful; the Rust compiler is correct | — |

`Correct` compares the host with one whose hashes are injective (`Ideal`). A 32-byte hash that
hashes everything cannot meet it: it has collisions. So `core` applies to the real host `H`
through `guard H sha used`: `H`, but failing on any hash input outside `used`, the inputs hashed
in the execution. `correct_of_computes`: if `sha` has no collision in `used`, that host is `Correct`.
That each run of `H` is one of `guard H sha used`, for `used` large enough, is not stated in Lean.

`Sanity.lean` has a host that meets `Correct` and `Says`. All fields of `Correct` are used in
the proof. What a kernel's "yes" is worth is A7: `Correct` says nothing of
`kernel_accepts`.

**Not written yet**: a real `Host` (the CE decoder, SHA-256, the kernel adapters, ML-DSA) and
the zkVM program around the core. Until then `Correct` is an assumption about code that does
not exist, and nothing here can make a receipt. That code must also:

- encode a journal in one way only, and refuse `kernels` or `ax(d)` that are not strictly
  sorted (the core uses them as sets);
- fail on arithmetic overflow, as Aeneas's model does: `overflow-checks = true` in the
  profile of the program's root crate;
- refuse a kernel ID that the image does not contain, and a verifier's leaf that does not
  decode.

## Tests

`cargo test` runs the code on a toy host (`tests/toy.rs`): an honest module and a public
development that uses it pass; and each check refuses an input that only it refuses.

## Building the proof

```sh
cargo test
AENEAS=<release dir> ./extract.sh      # writes lean/MarginCore/Extracted.lean
cd lean && lake build && lake env lean Axioms.lean
```

- Aeneas `nightly-2026.12.21-6aaefc2` (Linux x86-64 release archive, SHA-256
  `95f26748677273e24d451bc9e2e02367343121b0a6011b6f842f9f166b40ee97`). Its Lean library is
  pinned to the same commit in `lean/lakefile.toml`. Its `charon` needs Rust
  `nightly-2026-11-25`.
- `lean/` shares its packages with `../model`: build the model first.
- `Extracted.lean` is committed, so that the proofs build without Aeneas. After a change to
  `src/`, run `extract.sh` again: a proof about an old translation says nothing of the new
  code.

## Speed

The checks search lists (names, axioms, `uses`) from the start each time, so their cost grows with the
square of the run's size. That is simple to read and to prove. Cycles in the zkVM are not measured yet.
