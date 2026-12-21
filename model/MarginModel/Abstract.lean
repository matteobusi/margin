/-
# Layer 1: the contract

`Abstract/Protocol.lean`: the protocol and the goal that every lower layer must prove.
It is the only file to read to know what the model proves.
`Abstract/Properties.lean`: other properties of every execution, whatever the layer.
`Abstract/Proofs.lean`: their proofs.

This layer imports nothing of Margin's: no journal, statement, check or format.
-/
module

public import MarginModel.Abstract.Protocol
public import MarginModel.Abstract.Properties
