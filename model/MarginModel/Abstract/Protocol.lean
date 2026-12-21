/-
# The contract: Margin's protocol and its goal

**This file is the only one to read to know what the model proves.** The other files fill
in its parameters (layers 2 and 3) or are proofs, which Lean checks.

**How the protocol is modelled.** As a *strand space* (StrandsLean). Each participant's
run is a *strand*: the list of messages it sends (`⊕`) and receives (`⊖`), in order. An
*execution* is any finite set of strands in which every message received was sent
before by a strand of the set (`Execution`, which spells out StrandsLean's bundles). The
attacker is a set of strands too (`Pen`): each one is a step it can take, so the
executions contain every attack the attacker can make.

**The participants.**

* An *owner* approves a journal by signing it.
* A *prover* runs an image (a program) on a witness, and publishes a *receipt*
  `zk i j`: "image `i` ran, and its output is journal `j`".
* Margin signs *trust lists* with its list key.
* A *verifier* receives signatures and a receipt, and accepts it or not.
* An owner *opens* one leaf of a run to someone, by sending the leaf's salt.
* The *attacker* controls the network, has the keys of the compromised principals, and
  runs images of its own.

**The assumptions.** A1 (zero-knowledge proofs): a receipt shows only its journal
(`Subterm`), and only a run makes a receipt of a good image (`Pen.prove`). A3
(signatures): only the holder of a key signs with it (`Pen.key`, `Pen.sign`).

**The goal** (`Refinement`, at the end): in every execution, if a verifier accepts a
receipt that it received, the statements it is shown hold. Four things are left open, and
a lower layer fixes them: what journals and trust lists are (`J`, `L`); which images are
*good*, that is, run the layer's program (`Good`); what it means for statements to hold
(`Holds`); and what the verifier checks (`Accepts`). The layer must then prove the goal.
It cannot weaken it: the goal is stated here.
-/
module

public import StrandsLean.Common.EmbeddedTraceStrands
public import StrandsLean.Common.Bundles

@[expose] public section

namespace MarginModel.Abstract

open StrandsLean

variable {J L : Type}

/-! ## Identifiers

Each kind of identifier has its own type, so that the model cannot use one for another. -/

/-- A principal: the holder of a signing key (an owner, or Margin's list key). -/
structure Principal where
  id : ℕ
  deriving DecidableEq, Repr

/-- An image ID: the program that a receipt says was run. -/
structure Image where
  id : ℕ
  deriving DecidableEq, Repr

/-! ## Messages -/

/-- Messages, over journals `J` and trust lists `L`. -/
inductive Msg (J L : Type) where
  /-- The empty message (StrandsLean needs one; never sent). -/
  | τ : Msg J L
  /-- Public data (in the model, only the tags of approvals). -/
  | data : ℕ → Msg J L
  /-- A journal. -/
  | jr : J → Msg J L
  /-- Trust lists. -/
  | lists : L → Msg J L
  /-- A secret: a proof that a prover keeps. -/
  | sec : ℕ → Msg J L
  /-- The salt of a run: a fresh random value, which its owner keeps. -/
  | salt : ℕ → Msg J L
  /-- `leafSalt m k`: the salt of leaf `k` of the run with salt `m`. Anyone with `m` can
  compute it; it shows neither `m` nor the salts of the other leaves. -/
  | leafSalt : ℕ → ℕ → Msg J L
  /-- The signing key of a principal. -/
  | priv : Principal → Msg J L
  /-- The signature of a principal on a message. It does not hide the message. -/
  | sig : Principal → Msg J L → Msg J L
  /-- A pair of messages. -/
  | pair : Msg J L → Msg J L → Msg J L
  /-- A receipt: image `i` ran on some witness and committed journal `j`. -/
  | zk : Image → Msg J L → Msg J L
  deriving DecidableEq

/-- `Subterm a b`: message `a` can be seen inside message `b`.

**Assumption A1 (zero knowledge).** Inside `zk i j`, only `j` can be seen: a receipt
does not show its witness. -/
def Subterm (a : Msg J L) : Msg J L → Prop
  | .sig k m => a = .sig k m ∨ Subterm a m
  | .pair g h => a = .pair g h ∨ Subterm a g ∨ Subterm a h
  | .zk i j => a = .zk i j ∨ Subterm a j
  | b => a = b

/-- (Lean plumbing: StrandsLean needs `Subterm` to be decidable.) -/
instance instDecidableSubterm [DecidableEq J] [DecidableEq L] (a : Msg J L) :
    (b : Msg J L) → Decidable (Subterm a b)
  | .τ | .data _ | .jr _ | .lists _ | .sec _ | .salt _ | .leafSalt _ _ | .priv _ =>
    inferInstanceAs (Decidable (a = _))
  | .sig _ m =>
    have := instDecidableSubterm a m
    inferInstanceAs (Decidable (_ ∨ _))
  | .pair g h =>
    have := instDecidableSubterm a g
    have := instDecidableSubterm a h
    inferInstanceAs (Decidable (_ ∨ _ ∨ _))
  | .zk _ j =>
    have := instDecidableSubterm a j
    inferInstanceAs (Decidable (_ ∨ _))

variable [DecidableEq J] [DecidableEq L]

/-- Messages are StrandsLean terms; `a ⊏ b` is `Subterm a b`. -/
instance : TermSig (Msg J L) where
  subterm := Subterm
  τ := .τ

/-- A strand: an identifier and a list of sent (`⊕`) and received (`⊖`) messages. -/
abbrev Strand (J L : Type) : Type := EmbeddedTraceStrand (Msg J L)

/-- Plain data: what journals and trust lists are made of. No key, signature, secret,
salt or receipt is plain. -/
def Plain : Msg J L → Prop
  | .data _ | .jr _ | .lists _ => True
  | .pair g h => Plain g ∧ Plain h
  | _ => False

/-- The two purposes of an owner's approval: publishing a final journal, and letting
another owner build on a module journal. A signature for one purpose is never a
signature for the other. -/
inductive Purpose where
  | publish | cite
  deriving DecidableEq

/-- What an owner signs to approve journal `j` for purpose `p`: a tag for the purpose,
with the journal. -/
def approval (p : Purpose) (j : J) : Msg J L :=
  .pair (.data (match p with | .publish => 0 | .cite => 1)) (.jr j)

/-! ## Guests and good images

A *guest* says what images do: `Run i w j` means "image `i`, run on witness `w`, can
commit `j`". A journal is always plain data. The *good* images (`Good`) are those that
run the guest (assumption A5). Every other image is the attacker's, whatever the guest
says (`Pen.forge`). -/

structure Guest (J L : Type) where
  Run : Image → Msg J L → Msg J L → Prop
  run_plain : ∀ {i w j}, Run i w j → Plain j

/-! ## Roles -/

/-- The attacker's steps. `KP a`: the key of principal `a` is compromised.

**Assumption A3 (signatures).** The only way to make `sig a m` is `sign`, which needs
`priv a`; only `key` sends `priv a`, and only if `a` is compromised. -/
inductive Pen (G : Guest J L) (Good : Image → Prop) (KP : Principal → Prop) : Strand J L → Prop
  /-- Say any data, journal or trust list. -/
  | data (d i : ℕ) : Pen G Good KP (i, [⊕ .data d])
  | jr (j : J) (i : ℕ) : Pen G Good KP (i, [⊕ .jr j])
  | lists (l : L) (i : ℕ) : Pen G Good KP (i, [⊕ .lists l])
  /-- Drop, copy, pair and split messages. -/
  | flush (g : Msg J L) (i : ℕ) : Pen G Good KP (i, [⊖ g])
  | tee (g : Msg J L) (i : ℕ) : Pen G Good KP (i, [⊖ g, ⊕ g, ⊕ g])
  | cat (g h : Msg J L) (i : ℕ) : Pen G Good KP (i, [⊖ g, ⊖ h, ⊕ .pair g h])
  | sep (g h : Msg J L) (i : ℕ) : Pen G Good KP (i, [⊖ .pair g h, ⊕ g, ⊕ h])
  /-- Use the key of a compromised principal; sign with any key it has. -/
  | key (a : Principal) (i : ℕ) : KP a → Pen G Good KP (i, [⊕ .priv a])
  | sign (a : Principal) (m : Msg J L) (i : ℕ) : Pen G Good KP (i, [⊖ .priv a, ⊖ m, ⊕ .sig a m])
  /-- Compute the salt of any leaf from a run's salt. -/
  | leafSalt (m k i : ℕ) : Pen G Good KP (i, [⊖ .salt m, ⊕ .leafSalt m k])
  /-- Read the message of a signature, the journal of a receipt. -/
  | unsign (a : Principal) (m : Msg J L) (i : ℕ) : Pen G Good KP (i, [⊖ .sig a m, ⊕ m])
  | journal (img : Image) (j : Msg J L) (i : ℕ) : Pen G Good KP (i, [⊖ .zk img j, ⊕ j])
  /-- Run any image on a witness it has, and make the receipt (A1: the only way to make
  a receipt of a good image). -/
  | prove (img : Image) (w j : Msg J L) (i : ℕ) : G.Run img w j → Pen G Good KP (i, [⊖ w, ⊕ .zk img j])
  /-- Make a receipt of an image of its own (one that is not good) for any plain journal. -/
  | forge (img : Image) (w j : Msg J L) (i : ℕ) : ¬ Good img → Plain j →
      Pen G Good KP (i, [⊖ w, ⊕ .zk img j])

/-- The honest roles. `Ap a m`: principal `a` decides to sign `m` (an owner approves a
journal; Margin's list key signs trust lists).

* `approve`: a signer signs only what it decides to.
* `prover`: the witness is `pair r x`. `r` (the receipts and approvals of the
  dependencies) comes from the network; `x` (its proofs, and approvals given to it
  directly) stays private, and holds only genuine approvals and no receipt.
* `verifier`: receives signatures (on trust lists) and a receipt. What it accepts is a
  layer's `Accepts`.
* `opening`: an owner sends the salt of leaf `k` of its run with salt `m`, to anyone,
  compromised principals included. (The leaf itself, and the proof that it is in the
  run's interface, are plain data, which the attacker may have anyway.) -/
inductive Honest (G : Guest J L) (Ap : Principal → Msg J L → Prop) : Strand J L → Prop
  | approve (a : Principal) (m : Msg J L) (i : ℕ) :
      Ap a m → Honest G Ap (i, [⊖ m, ⊕ .sig a m])
  | prover (img : Image) (r x j : Msg J L) (i : ℕ) :
      G.Run img (.pair r x) j →
      (∀ a m, Msg.sig a m ⊏ x → Ap a m) →
      (∀ i' d, ¬ Msg.zk i' d ⊏ x) →
      Honest G Ap (i, [⊖ r, ⊕ .zk img j])
  | verifier (sigs : Msg J L) (img : Image) (j : Msg J L) (i : ℕ) :
      Honest G Ap (i, [⊖ sigs, ⊖ .zk img j])
  | opening (m k : ℕ) (i : ℕ) :
      Honest G Ap (i, [⊕ .leafSalt m k])

/-! ## Executions

An execution is a *bundle* `B` (StrandsLean's `Bundle`): a finite graph. Its nodes
(`B.nodes`) are positions in strands: node `⟨s, k⟩` is the `k`-th message of strand `s`
(counting from 0). Its edges are of two kinds: `B.intra`, from a node to the next one on
the same strand; and `B.inter`, from a node that sends a message to a node that receives
it. `Execution` says when such a graph is a possible run of the protocol. It is
StrandsLean's `IsBundle` and `BundleInSS`, written out (`Proofs.lean`: `execution_iff`). -/

/-- A strand that may be in an execution: the attacker's, or an honest role's. -/
def Space (G : Guest J L) (Good : Image → Prop) (KP : Principal → Prop)
    (Ap : Principal → Msg J L → Prop) (s : Strand J L) : Prop :=
  Pen G Good KP s ∨ Honest G Ap s

/-- The message at node `n`, with its sign: entry `n.index` of the strand's list (past the
end of the list, `⊖ τ`). -/
def msgAt (n : Node (Strand J L)) : SignedTerm (Msg J L) :=
  n.strand.2.getD n.index (⊖ .τ)

/-- **An execution** of the protocol: a bundle `B` in which every strand is the
attacker's or an honest role's, and every message received was sent before. -/
structure Execution (G : Guest J L) (Good : Image → Prop) (KP : Principal → Prop)
    (Ap : Principal → Msg J L → Prop) (B : Bundle (Strand J L)) : Prop where
  /-- Every strand is the attacker's or an honest role's. -/
  roles : ∀ n ∈ B, Space G Good KP Ap n.strand
  /-- An `intra` edge goes from a node of `B` to the next node of its strand. -/
  intra : ∀ m n, (m, n) ∈ B.intra → m ∈ B ∧ n ∈ B ∧ n = ⟨m.strand, m.index + 1⟩
  /-- A strand is in `B` from its start: the node before a node of `B` is linked to it. -/
  from_start : ∀ m n, n ∈ B → n = ⟨m.strand, m.index + 1⟩ → (m, n) ∈ B.intra
  /-- An `inter` edge goes from a node of `B` that sends a message to a node of `B` that
  receives the same message. -/
  inter : ∀ m n, (m, n) ∈ B.inter → m ∈ B ∧ n ∈ B ∧ ∃ t, msgAt m = ⊕ t ∧ msgAt n = ⊖ t
  /-- Every node of `B` that receives a message receives it from exactly one node. -/
  received : ∀ n ∈ B, (∃ t, msgAt n = ⊖ t) → ∃! m, (m, n) ∈ B.inter
  /-- No cycle: following edges never leads back to the same node (so a message is
  received only after it was sent). -/
  acyclic : ∀ n, ¬ Relation.TransGen (fun a b ↦ (a, b) ∈ B.intra ∨ (a, b) ∈ B.inter) n n

/-- In execution `B`, a verifier received signatures `sigs` and the receipt
`zk i (jr j)`. -/
def Received (B : Bundle (Strand J L)) (sigs : Msg J L) (i : Image) (j : J) : Prop :=
  ∃ n0, (⟨(n0, [⊖ sigs, ⊖ .zk i (.jr j)]), 1⟩ : Node (Strand J L)) ∈ B

/-! ## The goal -/

/-- **A refinement**: a more concrete layer that keeps the goal. Its parameters are what
the layer is given: the guest `G`, the good images `Good`, the compromised principals
`KP`, what honest signers sign `Ap`, and `Holds j shown`: the statements `shown` (of
type `Stmt`), read in the context of journal `j`, hold. The layer chooses what the
verifier accepts (`Accepts a shown sigs i j`, on its own inputs `a`, the statements
`shown`, the signatures `sigs` and the receipt `zk i (jr j)`), and proves:

**`sound`: in every execution, if a verifier received a receipt and accepts it, the
statements it is shown hold.**

This is about soundness only: a verifier that accepts nothing is sound. `Sanity/` checks
that honest runs are accepted. -/
structure Refinement (G : Guest J L) (Good : Image → Prop) (KP : Principal → Prop)
    (Ap : Principal → Msg J L → Prop) {Stmt : Type} (Holds : J → List Stmt → Prop) (A : Type) where
  Accepts : A → List Stmt → Msg J L → Image → J → Prop
  sound : ∀ {B : Bundle (Strand J L)}, Execution G Good KP Ap B → ∀ a shown sigs i j,
    Received B sigs i j → Accepts a shown sigs i j → Holds j shown

/-! ## Not part of the contract

Definitions for the other properties (`Properties.lean`), which hold in every execution
whatever the layer. -/

/-- Message `t` is seen in execution `B`: it can be seen inside a message sent or
received. -/
def Seen (B : Bundle (Strand J L)) (t : Msg J L) : Prop :=
  ∃ n ∈ B, t ⊏ Node.unsTerm n

/-- The signatures in `m` are authentic: each by an uncompromised principal was approved
by that principal. -/
def Authentic (KP : Principal → Prop) (Ap : Principal → Msg J L → Prop) (m : Msg J L) : Prop :=
  ∀ a x, Msg.sig a x ⊏ m → ¬ KP a → Ap a x

/-- Journal `j` is valid for image `i`: a run of `i` on some witness `w` commits it, the
signatures in `w` are authentic, and every receipt of `i` in `w` is valid too; or `i` is
not good, and `j` is plain. -/
inductive Valid (G : Guest J L) (Good : Image → Prop) (KP : Principal → Prop)
    (Ap : Principal → Msg J L → Prop) (i : Image) : Msg J L → Prop
  | mk (w j : Msg J L) : G.Run i w j → Authentic KP Ap w →
      (∀ d, Msg.zk i d ⊏ w → Valid G Good KP Ap i d) → Valid G Good KP Ap i j
  | forged (j : Msg J L) : ¬ Good i → Plain j → Valid G Good KP Ap i j

end MarginModel.Abstract
