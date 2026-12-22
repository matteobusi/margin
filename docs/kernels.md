# Kernels (draft for DESIGN.md v2)

Status: draft, 2026-12-14.

## Candidates

| Kernel | Language | Proof | In the guest | Input requirements |
|---|---|---|---|---|
| nanoda | Rust | none | yes (releases up to 0.0.9) | accepts statement-only openings (axioms) |
| con-ron | Rust | refines con-leche through Aeneas (`main_no_False`) | yes (spike, `spike/con-ron`) | full openings only today (needs a statement-only mode, below); no `sorry` in any declaration; re-checks the environment it is given |
| con-leche | Lean | consistency proof | no: needs compiled Lean in the guest | as con-ron |
| lean4lean | Lean | partial | no: as con-leche | — |

## Decisions

| Decision | Why |
|---|---|
| The image contains nanoda and con-ron | con-ron has a proof; nanoda is independent of it (code, author, algorithm) |
| The prover chooses the kernels of each run (`docs/protocol.md`) | one image for cheap and strong proofs |
| Input preparation follows the strictest kernel chosen | with con-ron: environment openings in full (until environment receipts); dependency theorems are always statement-only (`docs/protocol.md`, "Interface") |
| con-ron needs a mode that accepts theorems given as statements in its context, with its theorem restated relative to that context (what it accepts holds if the context does) and the Aeneas refinement redone; never as a patch | cones never carry proofs, so a run with dependencies opens their theorems statement-only; environment receipts need the same mode |
| Default verifier policy: nanoda, for now | con-ron costs about 10–15 times more cycles today (spike); switch the default to "con-ron and nanoda" once that cost is down |
| Two independent kernels stay the goal; the 2026-12-12 roadmap decision "two kernels must agree" is the target, not today's default | `docs/protocol.md`, "What a receipt guarantees today" |
| con-ron's cost on large environments needs environment receipts | it re-checks every environment declaration in full in every run; open question in `docs/protocol.md` |
| Kernel IDs include a `config` hash | nanoda runs with `unsafe_permit_all_axioms`; a different configuration is a different kernel. The guest refuses user axioms itself (`userKinds`, K4), so A7 asks nothing of the kernel about them |
| Every kernel adds exactly `names(d)` for a declaration (K6) | the guest's name checks use `names(d)`; nested blocks, whose auxiliary recursors depend on each kernel's analysis, are refused in modules in `ce1` |
| A statement form is given to a kernel as an axiom with its name, universe parameters and type (K2) | nanoda accepts it so; until con-ron has its statement-only mode, a run with con-ron opens the environment in full and has no dependencies, so policies requiring con-ron accept no composed receipt |
| Forbidden constants (`sorryAx`, …) rejected in every user declaration of a module | one rule for every kernel |
| Patches as for nanoda: in `third_party/`, checked by CI, the patch hash in the kernel ID; never inside what con-ron's theorem covers | keep each kernel's assurance |
| con-leche and lean4lean later | after a spike that runs compiled Lean in the guest |

## Spike results (con-ron in the guest, 2026-12-14)

Lean v4.36.0, Init environment, everything opened in full; cycles from `margin execute`.

| Input | nanoda | con-ron |
|---|---|---|
| demo (3 user, 37 environment declarations) | 4.4 M | 394 M |
| `a` (3 user, 1,258 environment declarations) | 191 M | 2,808 M |
| `lists` (15 user, 1,293 environment declarations) | 251 M | 2,906 M |

Where con-ron's cycles go:

1. start-up, about 390 M per run (being profiled);
2. writing NDJSON, about 270 M on `a`: 58 % is our dependency sort, which the prover can
   supply instead (a wrong order only makes con-ron reject);
3. re-checking the environment declarations: the bulk; it grows with the environment
   cone. No patch: a trusted prefix would void con-ron's theorem. Environment receipts
   checked by con-ron are the way out.
