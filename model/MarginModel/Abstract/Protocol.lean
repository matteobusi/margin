/-
# Layer 1: Margin's protocol, abstractly

The protocol as a strand space, with journals and trust lists left abstract (types `J`
and `L`). Read this file first: it is the whole protocol at the level of who sends what.

**The goal** (`Refinement`, end of this file): if a verifier accepts a receipt it
received, the statements it is shown hold. Which images are good (`Good`), what
statements are and what "hold" means (`Holds`) are parameters; a more concrete layer is a
`Refinement` for them: it chooses what the verifier checks (`Accepts`), and proves the
goal in every execution, where every image outside `Good` is the attacker's. A layer that breaks the protocol cannot prove the goal. Layer 2 (`Spec/`) and
layer 3 (`Concrete/`) are such refinements, for the same `Good` and `Holds`.

**The protocol.**

* An *owner* has a signing key. It approves a journal by signing it (`approval`).
* A *prover* runs an image `i` on a witness `pair r x` and publishes the receipt
  `zk i j` of the journal `j`. `r` (receipts and approvals of the dependencies) comes from
  the network; `x` (its proofs) stays private.
* Margin signs *trust lists* with its list key.
* A *verifier* receives signatures and a receipt.
* An owner *opens* a leaf of its run to someone: it sends the leaf's salt.
* The *attacker* controls the network, and has the keys of the compromised principals.

**The assumptions at this level.**

* A1 (zero knowledge, knowledge soundness): a receipt shows only its journal (`Subterm`),
  and a receipt of a good image is made only by running it on a witness (`Pen.prove`,
  `Honest.prover`). The attacker's own images commit anything (`Pen.forge`).
* A3 (signatures): only the holder of a key signs with it (`Pen.key`, `Pen.sign`).

A5 (the guest is correct) is not an assumption here: a refinement must prove the goal
for its own guest `G`.

**The properties at this level** (proofs in `Proofs.lean`, statements in
`Properties.lean`): keys stay secret; signatures of honest principals were approved;
every receipt is valid (`Valid`: a run made it, from authentic signatures and valid
receipts); the signatures a verifier receives are authentic; proofs and run salts are
never sent; a leaf's salt is sent only by an opening of that leaf. They hold for every
guest, so for every refinement.
-/
module

public import StrandsLean.Common.EmbeddedTraceStrands
public import StrandsLean.Common.Bundles

@[expose] public section

namespace MarginModel.Abstract

open StrandsLean

variable {J L : Type}

/-! ## Principals and images

Each kind of identifier has its own type, so that the model cannot use one for another. -/

/-- A principal: the holder of a signing key (an owner, or Margin's list key). -/
structure Principal where
  id : ℕ
  deriving DecidableEq, Repr

/-- An image ID: the program that a receipt says was run. -/
structure Image where
  id : ℕ
  deriving DecidableEq, Repr

instance {n : ℕ} : OfNat Principal n := ⟨⟨n⟩⟩
instance {n : ℕ} : OfNat Image n := ⟨⟨n⟩⟩
@[simp] theorem Principal.ofNat (n : ℕ) : (OfNat.ofNat n : Principal) = ⟨n⟩ := rfl
@[simp] theorem Image.ofNat (n : ℕ) : (OfNat.ofNat n : Image) = ⟨n⟩ := rfl

/-! ## Messages -/

/-- Messages, over journals `J` and trust lists `L`. -/
inductive Msg (J L : Type) where
  /-- The void term (StrandsLean needs one; never in a trace). -/
  | τ : Msg J L
  /-- Public data (in the model, only the tags of approvals). -/
  | data : ℕ → Msg J L
  /-- A journal. -/
  | jr : J → Msg J L
  /-- Trust lists. -/
  | lists : L → Msg J L
  /-- A secret atom: a proof that a prover keeps. -/
  | sec : ℕ → Msg J L
  /-- The salt of a module run: a fresh random value, which its owner keeps. -/
  | salt : ℕ → Msg J L
  /-- `leafSalt m k`: the salt of leaf `k` of the run with salt `m`. Anyone with `m` can
  compute it; it shows neither `m` nor the salts of the other leaves. -/
  | leafSalt : ℕ → ℕ → Msg J L
  /-- The signing key of principal `a`. -/
  | priv : Principal → Msg J L
  /-- The signature of principal `a` on `m`. It does not hide `m`. -/
  | sig : Principal → Msg J L → Msg J L
  /-- Pairing. -/
  | pair : Msg J L → Msg J L → Msg J L
  /-- A receipt: image `i` ran on some witness and committed journal `j`. -/
  | zk : Image → Msg J L → Msg J L
  deriving DecidableEq

/-- Subterms: what is visible inside a message.

**Assumption A1 (zero knowledge).** The subterms of `zk i j` are itself and the subterms
of `j`. The witness is not a subterm: a receipt shows its journal and nothing else.
(Knowledge soundness, the other half of A1, is the `prove` rule of the attacker: a
receipt of a good image is made only from a witness.) -/
def Subterm (a : Msg J L) : Msg J L → Prop
  | .sig k m => a = .sig k m ∨ Subterm a m
  | .pair g h => a = .pair g h ∨ Subterm a g ∨ Subterm a h
  | .zk i j => a = .zk i j ∨ Subterm a j
  | b => a = b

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

/-- A strand: an identifier and a trace of sent (`⊕`) and received (`⊖`) messages. -/
abbrev Strand (J L : Type) : Type := EmbeddedTraceStrand (Msg J L)

/-- Plain data: what journals and trust lists are made of. -/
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

/-! ## Guests

A guest is a relation `Run i w j`: "image `i`, run on witness `w`, commits `j`". The
only fact about all images is that a journal is plain data. A layer chooses the guest
and the *good* images (`Good`): those that run the layer's guest (A5). Every other image
is the attacker's: it commits anything (`Pen.forge`), whatever the guest says. -/

structure Guest (J L : Type) where
  Run : Image → Msg J L → Msg J L → Prop
  run_plain : ∀ {i w j}, Run i w j → Plain j

/-! ## Roles -/

/-- The attacker (penetrator strands). `KP a`: the key of `a` is compromised. `Good`: the
images that run the guest; the attacker builds and runs any other image.

**Assumption A3 (unforgeable signatures).** The only way to make `sig a m` is `sign`,
which needs `priv a`; only `key` emits `priv a`, and only when `a` is compromised. -/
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
  /-- Prove: run any image on a witness it has, and make the receipt. -/
  | prove (img : Image) (w j : Msg J L) (i : ℕ) : G.Run img w j → Pen G Good KP (i, [⊖ w, ⊕ .zk img j])
  /-- Prove with an image of its own: one that is not good commits any plain journal. -/
  | forge (img : Image) (w j : Msg J L) (i : ℕ) : ¬ Good img → Plain j →
      Pen G Good KP (i, [⊖ w, ⊕ .zk img j])

/-- The honest roles. `Ap a m`: principal `a` decides to sign `m` (an owner approves a
journal; Margin's list key signs trust lists).

* `approve`: a signer signs only what it decides to.
* `prover`: the witness is `pair r x`. `r` (the dependency receipts and approvals it was
  sent) comes from the network; `x` (its proofs, and approvals given to it directly) stays
  private. It holds only genuine approvals, and no receipts, in `x`.
* `verifier`: receives signatures (on trust lists) and a receipt. What it checks is a
  refinement's `Accepts`; it is also shown statements, which the goal is about.
* `opening`: an owner opens leaf `k` of its run with salt `m` to someone: the
  leaf's entry and the proof that it is in the run's interface (plain data, which the
  attacker may have anyway) and the leaf's salt. It may be sent to anyone, compromised
  principals included. -/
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

/-- The strand space: every strand of an execution (a bundle) is the attacker's or an
honest role. -/
def Space (G : Guest J L) (Good : Image → Prop) (KP : Principal → Prop)
    (Ap : Principal → Msg J L → Prop) (s : Strand J L) : Prop :=
  Pen G Good KP s ∨ Honest G Ap s

/-- An execution: a bundle (a finite, causally well-formed set of strand nodes in which
every message received was sent) whose strands are all attacker or honest strands. -/
def Execution (G : Guest J L) (Good : Image → Prop) (KP : Principal → Prop)
    (Ap : Principal → Msg J L → Prop) (B : Bundle (Strand J L)) : Prop :=
  IsBundle B ∧ BundleInSS B (Space G Good KP Ap)

/-- Message `t` is seen in execution `B`: it occurs inside a message sent or received. -/
def Seen (B : Bundle (Strand J L)) (t : Msg J L) : Prop :=
  ∃ n ∈ B, t ⊏ Node.unsTerm n

/-- A verifier strand of execution `B` received signatures `sigs` and the receipt
`zk i (jr j)`. -/
def Received (B : Bundle (Strand J L)) (sigs : Msg J L) (i : Image) (j : J) : Prop :=
  ∃ n0, (⟨(n0, [⊖ sigs, ⊖ .zk i (.jr j)]), 1⟩ : Node (Strand J L)) ∈ B

/-! ## What receipts give -/

/-- The signatures in `m` are authentic: each by an uncompromised principal was approved
by that principal. -/
def Authentic (KP : Principal → Prop) (Ap : Principal → Msg J L → Prop) (m : Msg J L) : Prop :=
  ∀ a x, Msg.sig a x ⊏ m → ¬ KP a → Ap a x

/-- A message `j` is valid for image `i`: either some witness `w` makes `i` commit it, the
signatures in `w` are authentic, and every receipt of image `i` in `w` is valid too; or
`i` is not good, and `j` is plain. -/
inductive Valid (G : Guest J L) (Good : Image → Prop) (KP : Principal → Prop)
    (Ap : Principal → Msg J L → Prop) (i : Image) : Msg J L → Prop
  | mk (w j : Msg J L) : G.Run i w j → Authentic KP Ap w →
      (∀ d, Msg.zk i d ⊏ w → Valid G Good KP Ap i d) → Valid G Good KP Ap i j
  | forged (j : Msg J L) : ¬ Good i → Plain j → Valid G Good KP Ap i j

/-! ## The contract

What every layer below must give. A layer is given:

* `Good`: the images that run the layer's guest (A5). Every other image is the
  attacker's (`Pen.forge`).
* What statements are (`Stmt`), and what it is for statements to hold (`Holds j shown`:
  the statements `shown`, read in the context of journal `j`, are true).

These are parameters, not choices of the layer: the layer cannot weaken them. -/

/-- **A refinement of the protocol**, for guest `G`, compromised principals `KP`, signers'
decisions `Ap`, good images `Good`, and meaning `Holds`. It chooses the verifier's
decision `Accepts a shown sigs i j`: on its local inputs `a` (of type `A`), the
statements `shown` it is shown, the signatures `sigs` it received, and the receipt
`zk i (jr j)`. It proves the goal (`sound`): in every execution, if a verifier received
`sigs` and `zk i (jr j)` and accepts them, the shown statements hold.

How the layer proves `sound` is its own business (layer 2 uses an invariant of its
guest). The contract says nothing about completeness: a verifier that accepts nothing
is sound. `Sanity/` checks that honest runs are accepted. -/
structure Refinement (G : Guest J L) (Good : Image → Prop) (KP : Principal → Prop)
    (Ap : Principal → Msg J L → Prop) {Stmt : Type} (Holds : J → List Stmt → Prop) (A : Type) where
  Accepts : A → List Stmt → Msg J L → Image → J → Prop
  sound : ∀ {B : Bundle (Strand J L)}, Execution G Good KP Ap B → ∀ a shown sigs i j,
    Received B sigs i j → Accepts a shown sigs i j → Holds j shown

end MarginModel.Abstract
