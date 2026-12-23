# margin-core

The code of Margin that decides, in Rust, with a machine-checked proof that it keeps the
guarantees of the protocol model (`../model`).

- `guest::check` decides whether a run may commit a journal.
- `verifier::verify` decides whether a verifier accepts a receipt.

Both only *check*: the prover proposes everything, the journal included. The crate has no
`unsafe`, and no dependency (`serde` is optional, and the proof is about the crate without it).
What it needs from outside is in one trait, `real::Outside`: SHA-256, the kernels, receipts and
signatures. `../shell` has that code.

## What is proved

`real` (`lean/MarginCore/Real/Refinement.lean`): this code, with its real declarations, bytes
and hash inputs, is a `Refinement` of layer 1 of the model. So the model's P1–P8 (soundness,
truth, approval, attribution, completeness, zero knowledge, hiding, composition) hold for it,
for every execution, attacker included.

`lean/MarginCore/Real/Properties.lean` states each one for the Rust functions. They are
**results of the refinement**: P1–P7 are layer 1's theorems applied to `real`, with no further
proof about the code; P8 is layer 1's theorem about any guest. `real_shown_true` is what a reader
gets: if `verify` accepts, the statements shown are true. It is P2 for `real`, with Margin's
assumptions A6–A8.

**Terms are tables**: each distinct subterm once (`src/table.rs`). `check` refuses a declaration
of the module, or one opened from the environment, with a table that is not the only valid one
of its term (`run_tables` and `table_unique`, in `lean/MarginCore/Real/Tables.lean`).

It is proved in two steps. `core`: `check` and `verify` refine layer 1 with any host that is
`Correct`. `real_correct`: the real host is, if SHA-256 has no collision among the inputs hashed.

## What to read

1. Layer 1 of the model, and `margin_fills` (`../model/README.md`, "How to check it").
2. `lean/MarginCore/Real/Refinement.lean`: `Assumed`, `realGuest`, `RealAccepts` and `real`.
   They call the Rust functions by name.
3. `lean/MarginCore/Real/Properties.lean`: P1–P8, as statements about the Rust code.
4. `lean/MarginCore/Real/Host.lean`: `Hashes` and `OutsideSays`, all that is assumed of the
   code outside the crate.
5. `lean/MarginCore/Refinement.lean`: `core_fills`, which says what the words of layer 1 mean
   here.
6. The output of `cd lean && lake env lean Axioms.lean`: only Lean's standard axioms.

The Rust code need not be read to believe the guarantees; nor `Proofs/`, nor
`Extracted.lean` (Aeneas's output).

## What is assumed

Besides the assumptions of the model (A1–A3, A5–A8):

| Assumption | Where |
|---|---|
| SHA-256 is a function, with no collision among the inputs hashed (A5) | `Assumed.hashes`, `Assumed.no_collision` |
| The code outside takes as verified only receipts and signatures that are there (A1, A2) | `OutsideSays` |
| Good images run `guest::check`, and commit its journal only if it passes (A4) | `realGuest` |
| `ce::builtin_names` has every name that nanoda treats specially (K3) | `Assumed.builtins_named` |
| Aeneas's translation is faithful; the Rust compiler is correct | — |

Failing is always safe: each statement about the code is "if it returns, then …". What a
kernel's "yes" is worth is A7: nothing is assumed of `kernel_accepts`.

`../shell/README.md` lists the code that these are about, and two conditions of use: an owner's key
signs only Margin's approvals, and a kernel is sound for any hints of the prover.

Two things are read, not proved in Lean:

- `Assumed.inputs` stands for all that an execution hashed: in the runs, in the verifiers, and
  when the listed environments were built. `keep O inputs` is `O` with a hash
  that fails on other inputs: a run that hashes only `inputs` returns the same with both.
- Aeneas's arithmetic fails on overflow. So the profile of each program's root crate must have
  `overflow-checks = true`.

`Sanity.lean` has a host that meets `Correct` and `Says`, so these can hold.

## The rule: our code is not in the assumptions

**An assumption may be only about what others made**: RISC Zero, SHA-256 and ML-DSA, the compiler and
Aeneas, the kernels. For code of ours that an assumption speaks of, we prove that the code meets it.

- **It composes.** Each such proof goes into `real`. So the model's P1–P8 hold for the whole, with fewer
  assumptions. A proof about one part alone is not enough.
- **A change that breaks a guarantee breaks a proof.** So we optimize only code that is under `real`, or that
  nothing trusts.
- **Glue is the only exception**: the lines that call the zkVM, a kernel or a library. Glue passes data; it
  decides nothing and transforms nothing. `../shell/README.md` lists it, with what must be true of it.
- **Statements stay short.** The rule moves trust from code to the statements of theorems, which a person must read.

The code does not follow the rule yet. What is left:

| Our code | Assumption | To do |
|---|---|---|
| the adapter, `../shell/nanoda/src/` | A7 | a pure part here, proved: its records describe exactly the declarations that were checked. Outside, only glue |
| the patch of nanoda's parser, `../third_party/nanoda-patches/` | A7 | a smaller entry point, or a proof |
| `run` and the reading of its input, `../shell/run/`, `../shell/zkvm/guest/` | A4 | logic moves here; glue stays |
| `builtin_names` in `src/ce.rs` | K3 (`builtins_named`) | compare with the names in nanoda's source, in CI |
| the reading of lists, `../shell/verifier/src/lists.rs` | A6 | logic moves here |
| what a reader sees, `../shell/verifier/src/show.rs` | the reader's | prove that different statements are shown differently |
| what `margin show` writes, `../shell/zkvm/margin/src/{lean.rs,Show.lean}` | the reader's, if they use it | nothing to prove here: Lean reads each text back. `margin verify` does without it |
| what `show.rs` sets aside (`shown`) | the reader's | a pure part here, proved: each published declaration is in exactly one list; what is set aside is a theorem, has a type `Decidable p`, or is mentioned only by such ones. Until then, `--full` shows all |
| the comparison with an environment's index, `../shell/prover/src/env.rs` | none: the guest checks its result | nothing to prove. The list builder uses the same code: see its row |
| the list builder, `../shell/lists/`, `../shell/prover/src/export.rs` | A6 | last: Lean's kernel checks its result again, and anyone can compute it |
| the website | the reader's | stays small; `margin verify` does without it |

## Tests

`cargo test` runs the code on a toy host (`tests/toy.rs`): an honest module and a public
development that uses it pass; and each check refuses an input that only it refuses.
`tests/bytes.rs` compares the encoder with the byte vectors of the model, and checks that wrong
tables are refused. `../shell` tests the
real host, with nanoda.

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

Reading a table takes time linear in its size. Names are looked up by binary search in
`Input::index`, which the prover gives. Nothing is assumed of the index: `find` compares the name
that it finds, and `names_unique` looks up every name of the run and must get its own place back.
The other lists (axioms, `uses`, the interface and its cone) are searched from the start each
time: that is simple to read and to prove, but the cost of the interface's checks grows with the
square of its size. The run of a
small development (`../shell/prover/tests/Demo.lean`: 3 declarations, 23 of the environment)
takes 18 million cycles in the zkVM, with nanoda and one signature check.
