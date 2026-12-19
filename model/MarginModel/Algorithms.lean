/-
# Layer 2: the algorithms

`Protocol.lean` (layer 1) states what each role checks. Here each role is a function that
runs: what it receives, the steps in order, and what it returns. Each comes with a
refinement theorem: whatever the function accepts, layer 1 accepts, so the properties of
`Properties.lean` hold for the function.

* `Algorithms/Tree.lean`: the shape of interface trees (RFC 9162's) and the order of
  hashes, which layer 1 leaves free.
* `Algorithms/Verifier.lean`: `verify`, and `verify_accepted`.
* `Algorithms/Guest.lean`: `run` (Margin's image), `execution_refines`, `system_sound`
  (with `verify`), and `run_complete` (honest inputs are committed).
* `Algorithms/Honest.lean`: where honest roles must agree: the owner's openings pass the
  citer's `openedOnRoot` (`openLeaf_ok`); the guest's public journals pass the verifier's
  checks on the receipt (`receipt_checks`).
-/
module

public import MarginModel.Algorithms.Tree
public import MarginModel.Algorithms.Verifier
public import MarginModel.Algorithms.Guest
public import MarginModel.Algorithms.Honest
