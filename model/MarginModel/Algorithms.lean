/-
# Layer 2: the algorithms

`Protocol.lean` (layer 1) states what each role checks. Here each role is a function that
runs: what it receives, the steps in order, and what it returns. Each comes with a
refinement theorem: whatever the function accepts, layer 1 accepts, so the properties of
`Properties.lean` hold for the function.

* `Algorithms/Verifier.lean`: `verify`, and `verify_accepted`.
-/
import MarginModel.Algorithms.Verifier
