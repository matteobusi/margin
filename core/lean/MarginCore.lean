/-
# Layer 4: Margin's core, in Rust

Read `Refinement.lean` first: `core` is layer 1's refinement for the Rust code in
`core/src`, translated by Aeneas (`Extracted.lean`). `Host.lean` has the assumptions,
`Reading.lean` what the code's values mean in layer 2; `Hashing.lean` shows that
a host with a real hash meets them, on inputs without collisions; `Sanity.lean`, that an ideal
one does. `Proofs/` need not be read.
-/
module

public import MarginCore.Refinement
public import MarginCore.Real.Properties
public import MarginCore.Real.Tables
public import MarginCore.Sanity
