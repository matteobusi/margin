/-
# Layer 4: Margin's core, in Rust

Read `Refinement.lean` first: `core` is layer 1's refinement for the Rust code in
`core/src`, translated by Aeneas (`Extracted.lean`). `Host.lean` has the assumptions,
`Reading.lean` what the code's values mean in layer 2; `Sanity.lean` shows that the
assumptions can hold. `Proofs/` need not be read.
-/
module

public import MarginCore.Refinement
public import MarginCore.Sanity
