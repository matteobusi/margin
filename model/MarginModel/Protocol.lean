/-
# Margin's protocol: the model

The definitions that the properties in `Properties.lean` depend on, with no proofs. Read
them in this order:

1. `Protocol/Abstract.lean`: **the protocol**, as a strand space over abstract journals
   and trust lists: messages, the attacker, the honest roles, valid receipts, and the
   guest's contract (`Preserves`). Assumptions A1, A3, and A5 abstractly.
2. `Protocol/Data.lean`: statements, declarations, journals, trust lists, interface
   commitments (A2). The abstract messages over these.
3. `Protocol/Guest.lean`: what Margin's image checks (`Check.holds`, A5), and the
   invariant it keeps (`GoodTree`: a good tree of runs).
4. `Protocol/Verifier.lean`: what the verifier checks (`VCheck.holds`), and the trust
   lists (A4).
5. `Protocol/Meaning.lean`: what statements mean (A8), kernels (A6, A7, A9), correct
   environments, and what an accepted receipt gives (`Accepted`).

**How the refinements connect.** The abstract protocol proves its properties for any
guest (`Proofs/Strands.lean`): in particular, a journal that a verifier receives from a
good image keeps the guest's invariant (`accepted_inv`). Each refinement then discharges
one abstract obligation:

* the guest: Margin's image keeps `GoodTree` (`guest_preserves`, `Proofs/Tree.lean`);
* the verifier: under A4, an accepted receipt is of a good image and a correct
  environment (`trusted_ok`, `Proofs/Verifier.lean`);
* the meaning: a good tree of runs, under A6–A9, checked only true statements
  (`runOK_holds`, `Proofs/Truth.lean`), which mean the same to a reader
  (`final_meaning`, `Proofs/Meaning.lean`).

`Properties.lean` composes them. Layers 2 (`Algorithms/`) and 3 (`Formats/`, `Link/`)
refine these definitions further: algorithms that decide the checks, and bytes.

Where `docs/protocol.md` and these files differ, these files are what is proved.
-/
module

public import MarginModel.Protocol.Abstract
public import MarginModel.Protocol.Data
public import MarginModel.Protocol.Guest
public import MarginModel.Protocol.Verifier
public import MarginModel.Protocol.Meaning
