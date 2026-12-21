/-
# Layer 1: the abstract protocol

Read `Abstract/Protocol.lean` (the protocol, and what a refinement must prove), then
`Abstract/Properties.lean` (what holds for every refinement). This layer imports
nothing of Margin's: no journal, statement, check or format.
-/
module

public import MarginModel.Abstract.Protocol
public import MarginModel.Abstract.Properties
