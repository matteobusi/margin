/-
# Layer 3: the concrete protocol

Layer 2 (`Spec.lean`) made concrete. Read in this order:

1. `Concrete/Algorithms.lean`: each role as a function that runs, and the Merkle
   commitment. Together they refine layer 2's refinement (`Algorithms.implementation`,
   by `Refinement.restrict`): they prove layer 1's goal for layer 2's `ShownTrue`
   (`system_true`), and `Accepted` (`system_sound`).
2. `Concrete/Formats.lean`: the bytes, and what makes hashing injective (A5 reduced to
   named collisions).
3. `Concrete/Link.lean`: component lemmas reading layer 2's notions off the bytes (not
   yet a refinement: README, "What is not modelled").

The Rust implementation, through Aeneas, is to refine this layer.
-/
module

public import MarginModel.Concrete.HashLaws
public import MarginModel.Concrete.Algorithms
public import MarginModel.Concrete.Formats
public import MarginModel.Concrete.Link
