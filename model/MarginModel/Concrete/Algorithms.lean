/-
# Layer 3: the algorithms

`Spec.lean` (layer 2) states what each role checks. Here each role is a function that
runs: what it receives, the steps in order, and what it returns. Each comes with a
refinement theorem: whatever the function accepts, layer 2 accepts. Together they refine
layer 2's refinement (`implementation`), so layer 1's `accepted_goal` gives them the
properties of `Spec/Properties.lean`.

* `Algorithms/Merkle.lean`: the interface commitment as a Merkle tree of RFC 9162's
  shape (`merkle`, binding from `HashLaws`), and the order of hashes.
* `Algorithms/Verifier.lean`: `verify`, and `verify_accepted`.
* `Algorithms/Guest.lean`: `run` (Margin's image), `implementation` (the refinement),
  `system_sound` and `system_true` (with `verify`), and `run_complete` (honest inputs
  are committed).
* `Algorithms/Honest.lean`: where honest roles must agree: the owner's openings pass the
  citer's `openedOnRoot` (`openLeaf_ok`); the guest's public journals pass the verifier's
  checks on the receipt (`receipt_checks`).
-/
module

public import MarginModel.Concrete.Algorithms.Merkle
public import MarginModel.Concrete.Algorithms.Verifier
public import MarginModel.Concrete.Algorithms.Guest
public import MarginModel.Concrete.Algorithms.Honest
