/-
# Layer 1: the contract

`Abstract/Protocol.lean`: the protocol, and what a lower layer must give.
`Abstract/Properties.lean`: the goal (soundness, zero knowledge, and that refinement
keeps them), then other properties of every execution, whatever the layer.
`Abstract/Proofs.lean`: the strand-space proofs.

To know what the model proves, read `Protocol.lean` and the goal in `Properties.lean`.

This layer imports nothing of Margin's: no journal, statement, check or format.
-/
module

public import MarginModel.Abstract.Protocol
public import MarginModel.Abstract.Properties
