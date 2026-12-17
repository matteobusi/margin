/-
# Layer 2: the algorithms

`Protocol.lean` (layer 1) states what each role checks. Here each role is a function that
runs: what it receives, the steps in order, and what it returns. Each comes with a
refinement theorem: whatever the function accepts, layer 1 accepts, so the properties of
`Properties.lean` hold for the function.

* `Algorithms/Verifier.lean`: `verify`, and `verify_accepted`.
* `Algorithms/Guest.lean`: `run` (Margin's image), `execution_refines`, `system_sound`
  (with `verify`), and `run_complete` (honest inputs are committed).
-/
import MarginModel.Algorithms.Verifier
import MarginModel.Algorithms.Guest
