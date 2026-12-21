/-
# Layer 2: Margin's protocol

Layer 1's parameters, filled in for Margin, and the proofs of its three facts.

**To trust the result**, read `Spec/Refinement.lean`: what Margin's kernels, claims,
verifier and shapes are (`margin`), and what soundness then gives a reader
(`ShownTrue`, `shown_true`). Then the definitions they use: the kernels and claims
(`Spec/Kernels.lean`), and the assumptions (`Spec/Meaning.lean`).

To read all of layer 2, in this order:

1. `Spec/Data.lean`: statements, declarations, journals, trust lists, interface
   commitments (A2). The abstract messages over these.
2. `Spec/Guest.lean`: what Margin's image checks (`Check.holds`, A5), and the
   invariant it keeps (`GoodTree`: a good tree of runs).
3. `Spec/Verifier.lean`: what the verifier checks (`VCheck.holds`), and the trust
   lists (A4).
4. `Spec/Meaning.lean`: what statements mean (A8), kernels (A7, A9), correct
   environments, and what an accepted receipt gives (`Accepted`).
5. `Spec/Kernels.lean`: layer 1's kernels for Margin: statements read in an
   environment, what a kernel accepts, the base, what a receipt claims, inputs of the
   same shape.
6. `Spec/Refinement.lean`: **the link to layer 1** (`margin`), and what soundness gives
   a reader (`shown_true`).
7. `Spec/Properties.lean`: what layer 1's guarantees give for Margin, steps of the
   proofs, and checks of the design.

The proofs (`Spec/Proofs/`):

* Margin's image keeps `GoodTree` (`guest_preserves`, `Proofs/Tree.lean`);
* so a valid receipt of a good image claims only statements that every kernel it lists
  checked (`margin_claims_checked`, `Proofs/Checked.lean`), and its journal is the same whatever
  the proofs (`margin_proof_free`);
* under A4, the verifier accepts only receipts of good images, shown exactly their
  claims (`margin_accepts_claims`), and only approved journals (from `GoodTree`); it accepts
  every run's receipt that it admits (`margin_admits_accepted`);
* a run names the owners of its dependencies (`margin_run_names_deps`); a sealed leaf leaves
  the journal the same once blinded (`margin_sealed_blind`);
* under A4 and A7–A9, sound kernels are sound in layer 1's sense (`kernels_sound`) and
  the base is true (`envBase_true`), so checked statements are true (`checked_true`).

Where `docs/protocol.md` and these files differ, these files are what is proved.
-/
module

public import MarginModel.Abstract
public import MarginModel.Spec.Data
public import MarginModel.Spec.Guest
public import MarginModel.Spec.Verifier
public import MarginModel.Spec.Meaning
public import MarginModel.Spec.Kernels
public import MarginModel.Spec.Refinement
public import MarginModel.Spec.Steps
