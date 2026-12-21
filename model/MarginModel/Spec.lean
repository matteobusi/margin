/-
# Layer 2: Margin's protocol

Layer 1's parameters, filled in for Margin, and the proof of layer 1's goal.

**To trust the goal**, read only `ShownTrue` (`Spec/Refinement.lean`: what "the shown
statements hold" means) and the definitions it uses (`Spec/Meaning.lean`), then check
the type of `margin`. The rest is how the goal is proved, and other properties.

To read all of layer 2, in this order:

1. `Spec/Data.lean`: statements, declarations, journals, trust lists, interface
   commitments (A2). The abstract messages over these.
2. `Spec/Guest.lean`: what Margin's image checks (`Check.holds`, A5), and the
   invariant it keeps (`GoodTree`: a good tree of runs).
3. `Spec/Verifier.lean`: what the verifier checks (`VCheck.holds`), and the trust
   lists (A4).
4. `Spec/Meaning.lean`: what statements mean (A8), kernels (A6, A7, A9), correct
   environments, and what an accepted receipt gives (`Accepted`).
5. `Spec/Refinement.lean`: **the link to layer 1**: what "the shown statements hold"
   means here (`ShownTrue`), and these choices as a `Refinement` for it (`margin`).
6. `Spec/Properties.lean`: the properties, with their complete statements.

The proof of layer 1's goal (`Spec/Proofs/`) uses an invariant of the guest:

* Margin's image keeps `GoodTree` (`guest_preserves`, `Proofs/Tree.lean`), so a journal
  received from a good image has it (`received_inv`);
* under A4, an accepted receipt is of a good image (`accepts_good`,
  `Proofs/Verifier.lean`), and `GoodTree` gives `Accepted` (`received_accepted`);
* under A6–A9, a good tree of runs checked only true statements (`runOK_holds`,
  `Proofs/Truth.lean`), which mean the same to a reader (`final_meaning`,
  `Proofs/Meaning.lean`): `accepted_true`.

Where `docs/protocol.md` and these files differ, these files are what is proved.
-/
module

public import MarginModel.Abstract
public import MarginModel.Spec.Data
public import MarginModel.Spec.Guest
public import MarginModel.Spec.Verifier
public import MarginModel.Spec.Meaning
public import MarginModel.Spec.Refinement
public import MarginModel.Spec.Properties
