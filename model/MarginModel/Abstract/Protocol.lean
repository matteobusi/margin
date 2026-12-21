/-
# Layer 1: Margin's protocol, abstractly

The protocol as a strand space, with journals and trust lists left abstract (types `J`
and `L`). Read this file first: it is the whole protocol at the level of who sends what.

A more concrete layer is a `Refinement` (end of this file): it says what journals are,
what good images check and keep (`Inv`), what the verifier checks (`Accepts`) and what
an accepted receipt gives (`Goal`), and it proves three obligations. `Properties.lean`
proves, once, that in every execution an accepted receipt gives `Goal`
(`accepted_goal`). A layer that breaks the protocol cannot prove its obligations, and
so cannot state its properties: layer 2 (`Spec/`) and layer 3 (`Concrete/`) get theirs
only from `accepted_goal`.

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
  and is made only by running an image on a witness (`Pen.prove`, `Honest.prover`).
* A3 (signatures): only the holder of a key signs with it (`Pen.key`, `Pen.sign`).
* A5, abstractly: a good image keeps an invariant (`Preserves`). A refinement says
  which images are good and which invariant they keep.

**The properties at this level** (proofs in `Proofs.lean`, statements in
`Properties.lean`): keys stay secret; signatures of honest principals were approved;
every receipt is valid (`Valid`: a run made it, from authentic signatures and valid
receipts); so a journal that a verifier receives from a good image keeps the invariant
(`received_inv`), and for any refinement, a receipt that a verifier accepts gives the
refinement's goal (`accepted_goal`); proofs and run salts are never sent; a leaf's salt
is sent only by an opening of that leaf.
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
receipt is made only from a witness.) -/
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

A guest is a relation `Run i w j`: "image `i`, run on witness `w`, commits `j`". Any image
may be run, the attacker's own included; the only fact about all images is that a
journal is plain data. -/

structure Guest (J L : Type) where
  Run : Image → Msg J L → Msg J L → Prop
  run_plain : ∀ {i w j}, Run i w j → Plain j

/-! ## Roles -/

/-- The attacker (penetrator strands). `KP a`: the key of `a` is compromised.

**Assumption A3 (unforgeable signatures).** The only way to make `sig a m` is `sign`,
which needs `priv a`; only `key` emits `priv a`, and only when `a` is compromised. -/
inductive Pen (G : Guest J L) (KP : Principal → Prop) : Strand J L → Prop
  /-- Say any data, journal or trust list. -/
  | data (d i : ℕ) : Pen G KP (i, [⊕ .data d])
  | jr (j : J) (i : ℕ) : Pen G KP (i, [⊕ .jr j])
  | lists (l : L) (i : ℕ) : Pen G KP (i, [⊕ .lists l])
  /-- Drop, copy, pair and split messages. -/
  | flush (g : Msg J L) (i : ℕ) : Pen G KP (i, [⊖ g])
  | tee (g : Msg J L) (i : ℕ) : Pen G KP (i, [⊖ g, ⊕ g, ⊕ g])
  | cat (g h : Msg J L) (i : ℕ) : Pen G KP (i, [⊖ g, ⊖ h, ⊕ .pair g h])
  | sep (g h : Msg J L) (i : ℕ) : Pen G KP (i, [⊖ .pair g h, ⊕ g, ⊕ h])
  /-- Use the key of a compromised principal; sign with any key it has. -/
  | key (a : Principal) (i : ℕ) : KP a → Pen G KP (i, [⊕ .priv a])
  | sign (a : Principal) (m : Msg J L) (i : ℕ) : Pen G KP (i, [⊖ .priv a, ⊖ m, ⊕ .sig a m])
  /-- Compute the salt of any leaf from a run's salt. -/
  | leafSalt (m k i : ℕ) : Pen G KP (i, [⊖ .salt m, ⊕ .leafSalt m k])
  /-- Read the message of a signature, the journal of a receipt. -/
  | unsign (a : Principal) (m : Msg J L) (i : ℕ) : Pen G KP (i, [⊖ .sig a m, ⊕ m])
  | journal (img : Image) (j : Msg J L) (i : ℕ) : Pen G KP (i, [⊖ .zk img j, ⊕ j])
  /-- Prove: run any image on a witness it has, and make the receipt. -/
  | prove (img : Image) (w j : Msg J L) (i : ℕ) : G.Run img w j → Pen G KP (i, [⊖ w, ⊕ .zk img j])

/-- The honest roles. `Ap a m`: principal `a` decides to sign `m` (an owner approves a
journal; Margin's list key signs trust lists).

* `approve`: a signer signs only what it decides to.
* `prover`: the witness is `pair r x`. `r` (the dependency receipts and approvals it was
  sent) comes from the network; `x` (its proofs, and approvals given to it directly) stays
  private. It holds only genuine approvals, and no receipts, in `x`.
* `verifier`: receives signatures (on trust lists) and a receipt. What it checks is a
  refinement's `Accepts`.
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
def Space (G : Guest J L) (KP : Principal → Prop) (Ap : Principal → Msg J L → Prop) (s : Strand J L) : Prop :=
  Pen G KP s ∨ Honest G Ap s

/-- An execution: a bundle (a finite, causally well-formed set of strand nodes in which
every message received was sent) whose strands are all attacker or honest strands. -/
def Execution (G : Guest J L) (KP : Principal → Prop) (Ap : Principal → Msg J L → Prop)
    (B : Bundle (Strand J L)) : Prop :=
  IsBundle B ∧ BundleInSS B (Space G KP Ap)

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

/-- A message `j` is valid for image `i`: some witness `w` makes `i` commit it; the
signatures in `w` are authentic; and every receipt of image `i` in `w` is valid too. -/
inductive Valid (G : Guest J L) (KP : Principal → Prop) (Ap : Principal → Msg J L → Prop) (i : Image) :
    Msg J L → Prop
  | mk (w j : Msg J L) : G.Run i w j → Authentic KP Ap w →
      (∀ d, Msg.zk i d ⊏ w → Valid G KP Ap i d) → Valid G KP Ap i j

/-- **The guest's contract (A5, abstractly).** The images in `Good` keep the invariant
`Inv`: a run of a good image `i` commits a message with `Inv i` if the signatures in its
witness are authentic, and every receipt of `i` in its witness has `Inv i`. -/
def Preserves (G : Guest J L) (Good : Image → Prop) (KP : Principal → Prop) (Ap : Principal → Msg J L → Prop)
    (Inv : Image → Msg J L → Prop) : Prop :=
  ∀ i w j, Good i → G.Run i w j → Authentic KP Ap w →
    (∀ d, Msg.zk i d ⊏ w → Inv i d) → Inv i j

/-! ## Refinements -/

/-- **A refinement of the protocol**, for guest `G`, compromised principals `KP` and
signers' decisions `Ap`. It chooses:

* `Good`: the images a verifier may trust; `Inv`: the invariant they keep;
* `Accepts a sigs i j`: the verifier's decision, on its local inputs `a` (of type `A`),
  the signatures `sigs` it received, and the receipt `zk i (jr j)`;
* `Goal a i j`: what an accepted receipt gives: the layer's property.

It proves three obligations: good images keep `Inv` (A5: `guest`); the verifier trusts
only good images, if its signatures are authentic (`trusts`); and `Inv` gives `Goal`
for what it accepts (`goal`). -/
structure Refinement (G : Guest J L) (KP : Principal → Prop) (Ap : Principal → Msg J L → Prop)
    (A : Type) where
  Good : Image → Prop
  Inv : Image → Msg J L → Prop
  Accepts : A → Msg J L → Image → J → Prop
  Goal : A → Image → J → Prop
  guest : Preserves G Good KP Ap Inv
  trusts : ∀ a sigs i j, Accepts a sigs i j → Authentic KP Ap sigs → Good i
  goal : ∀ a sigs i j, Accepts a sigs i j → Authentic KP Ap sigs → Inv i (.jr j) → Goal a i j

/-- **Refining a refinement**: a guest `G'` whose good images run only as `G`'s do, and a
verifier `Accepts'` that accepts only what `R`'s accepts (its inputs read by `f`), refine
the protocol with `R`'s goal. A lower layer that implements `R` needs only these two
facts. -/
def Refinement.restrict {G : Guest J L} {KP : Principal → Prop} {Ap : Principal → Msg J L → Prop}
    {A : Type} (R : Refinement G KP Ap A) {G' : Guest J L} {A' : Type} (f : A' → A)
    (Accepts' : A' → Msg J L → Image → J → Prop)
    (runs : ∀ i w j, R.Good i → G'.Run i w j → G.Run i w j)
    (accepts : ∀ a sigs i j, Accepts' a sigs i j → R.Accepts (f a) sigs i j) :
    Refinement G' KP Ap A' where
  Good := R.Good
  Inv := R.Inv
  Accepts := Accepts'
  Goal a := R.Goal (f a)
  guest i w j hG hr := R.guest i w j hG (runs i w j hG hr)
  trusts a sigs i j h := R.trusts (f a) sigs i j (accepts a sigs i j h)
  goal a sigs i j h := R.goal (f a) sigs i j (accepts a sigs i j h)

end MarginModel.Abstract
