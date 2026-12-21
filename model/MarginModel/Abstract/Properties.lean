/-
# Layer 1: what is proved

**Every guarantee of the model is here.** Lower layers only fill in `Refinement` and
prove its facts; what else they hold is listed in the README as checks of the design or
as steps of proofs, not as guarantees.

For every refinement (`Refinement`, in `Protocol.lean`) and every execution:

* **P1 Soundness** (`Refinement.soundness`): if a verifier accepts a receipt it received, it is
  shown exactly what the receipt claims, and every statement of it was checked by every
  kernel the receipt lists, from the receipt's base.
* **P2 Truth** (`Refinement.truth`): so, if one of these kernels is sound and the base is
  true, every statement shown is true, for any notion of truth.
* **P3 Approval** (`Refinement.approval`): the receipt's owner approved publishing it, and
  every owner whose modules it says it uses approved citing them, unless compromised.
* **P4 Attribution** (`Refinement.attribution`): every owner whose journal is in the
  receipt's tree is named by the receipt.
* **P5 Completeness** (`Refinement.completeness`): a verifier accepts
  every receipt of a run of a good image that it admits, shown all it claims.
* **P6 Zero knowledge** (`Refinement.zero_knowledge`): a good image's journal does not
  depend on the proofs in its private input. So an honest prover sends the same message
  whatever proofs it used: no execution can tell them apart.
* **P7 Hiding** (`Refinement.hiding`): content sealed under a key that is never opened
  does not change what anyone without the key learns (with A3).
* **Refinement keeps P1–P7** (`Refinement.restrict`): a layer with fewer runs and fewer
  acceptances than a refinement, which accepts what it admits, is a refinement, with the
  same claims, kernels, owners, shapes and seals; so all of the above hold for it too.

* **P8 Composition** (`Properties.receipts_valid`): every receipt seen of a good image
  was made by a tree of runs, on authentic signatures.

Then the properties of every execution that the proofs use, whatever the layer: keys,
signatures, openings. They use only A1 and A2 (proofs in `Proofs.lean`).
-/
module

public import MarginModel.Abstract.Proofs

@[expose] public section

namespace MarginModel.Abstract

open StrandsLean

variable {J L I : Type} [DecidableEq J] [DecidableEq L] {G : Guest J L I} {Good : Image → Prop}
  {KP : Principal → Prop} {Ap : Principal → Msg J L → Prop} {K : Kernels} {A : Type}
  {B : Bundle (Strand J L)}

/-! ## The goal -/

/-- **P1 Soundness.** In every execution, if a verifier accepts a receipt it received, every
statement it is shown was checked by every kernel the receipt lists, from the receipt's
base.

Why: the signatures it received are authentic (A2), so it accepts only statements that a
receipt of a good image claims (`accepts`); a receipt of a good image that is seen was
made by a tree of runs (A1, `receipts_valid`); and such a receipt claims only checked
statements (`checked`). -/
theorem Refinement.soundness (R : Refinement G Good KP Ap K A) (hE : Execution G Good KP Ap B)
    {a : A} {shown : List K.Stmt} {sigs : Msg J L} {i : Image} {j : J}
    (received : Received B sigs i j) (hacc : R.Accepts a shown sigs i j) :
    ∀ s ∈ shown, ∀ k ∈ R.kernels j, Checked K k (R.base j) s := by
  obtain ⟨hG, hclaims⟩ := R.accepts_claims (received_authentic hE received) hacc
  obtain ⟨_, hn⟩ := received
  have hv := receipt_valid hE.1 hE.2 i _ hn (.jr j) (sub_refl _)
  exact fun s hs ↦ R.claims_checked hG hv s (hclaims ▸ hs)

/-- **P2 Truth.** In every execution, if a verifier accepts a receipt it received, every
statement it is shown holds, for any notion of truth `Holds` for which one kernel the
receipt lists is sound and the receipt's base is true. -/
theorem Refinement.truth (R : Refinement G Good KP Ap K A) (hE : Execution G Good KP Ap B)
    {a : A} {shown : List K.Stmt} {sigs : Msg J L} {i : Image} {j : J}
    (received : Received B sigs i j) (hacc : R.Accepts a shown sigs i j) {Holds : K.Stmt → Prop}
    (hk : ∃ k ∈ R.kernels j, K.Sound Holds k) (hb : ∀ b, R.base j b → Holds b) :
    ∀ s ∈ shown, Holds s := by
  obtain ⟨k, hkj, hks⟩ := hk
  exact fun s hs ↦ (R.soundness hE received hacc s hs k hkj).holds hks hb

/-- **P5 Completeness.** A verifier accepts every receipt of a run of a good image that it
admits, shown all the receipt claims. So soundness is not had by accepting nothing.
(A fact each layer proves, `admits_accepted`: it is about the verifier alone.) -/
theorem Refinement.completeness (R : Refinement G Good KP Ap K A) {a : A} {sigs : Msg J L}
    {i : Image} {w : Msg J L} {x : I} {j : J} (hG : Good i) (hr : G.Run i w x (.jr j))
    (hadm : R.Admits a sigs i j) : R.Accepts a (R.claims i j) sigs i j :=
  R.admits_accepted hG hr hadm

/-- **P3 Approval.** In every execution, if a verifier accepts a receipt it received, its
journal is approved: its owner approved publishing it, and every owner whose modules it
says it uses approved citing them, unless compromised.

Why: the signatures it received are authentic (A2) and the receipt is valid (A1,
`receipts_valid`), so `approved` applies; the approvals are signatures, which only their
owners make (A2). -/
theorem Refinement.approval (R : Refinement G Good KP Ap K A) (hE : Execution G Good KP Ap B)
    {a : A} {shown : List K.Stmt} {sigs : Msg J L} {i : Image} {j : J}
    (received : Received B sigs i j) (hacc : R.Accepts a shown sigs i j) :
    Approved KP Ap R.owner R.uses j := by
  have ha := received_authentic hE received
  obtain ⟨_, hn⟩ := received
  exact R.accepts_approved ha hacc (receipt_valid hE.1 hE.2 i _ hn (.jr j) (sub_refl _))

/-- **P4 Attribution.** Every journal in the tree of a journal of a good image has its owner,
and the owners of the modules it says it uses, among those the journal names. So no
owner's work is used without being named. -/
theorem Refinement.attribution (R : Refinement G Good KP Ap K A) {i : Image} (hG : Good i)
    {j d : J} (h : InTree G i j d) : owners R.owner R.uses d ⊆ owners R.owner R.uses j := by
  induction h with
  | dep hr hd => exact R.run_names_deps hG hr _ hd
  | step _ _ ih ih' => exact fun a ha ↦ ih (ih' ha)

/-- **P7 Hiding.** Two honest provers that run a good image on the same received witness,
with private inputs that differ only in content sealed under the key `sealKey m k`,
send receipts whose journals have the same `blind m k`. In an execution in which no
owner opens that key, nobody sees it. With A3, the two runs look the same to everyone
in the execution, the attacker included.

Zero knowledge is the case of a key that no one ever opens, and a `blind` that forgets
nothing. -/
theorem Refinement.hiding (R : Refinement G Good KP Ap K A) (hE : Execution G Good KP Ap B)
    {img : Image} (hG : Good img) {r x : Msg J L} {inp inp' : I} {j j' : J} {m k : ℕ}
    (hr : G.Run img (.pair r x) inp (.jr j)) (hr' : G.Run img (.pair r x) inp' (.jr j'))
    (hs : R.Sealed m k inp inp')
    (hclosed : ∀ n, (⟨(n, [⊕ .sealKey m k]), 0⟩ : Node (Strand J L)) ∉ B) :
    R.blind m k j = R.blind m k j' ∧ ¬ Seen B (.sealKey m k) :=
  ⟨R.sealed_blind hG hr hr' hs, fun ⟨_, hn, h⟩ ↦
    let ⟨n, hn'⟩ := sealKey_opened hE.1 hE.2 hn h; hclosed n hn'⟩

/-- **P6 Zero knowledge.** An honest prover that runs a good image sends the same strand
for private inputs of the same shape: inputs that differ only in their proofs. So every
execution with one is an execution with the other, and no participant, the attacker
included, can tell which proofs it used.

This is about the protocol: that receipts show only their journal is A1. -/
theorem Refinement.zero_knowledge (R : Refinement G Good KP Ap K A) {img : Image} (hG : Good img)
    {r x : Msg J L} {inp inp' : I} {j j' : Msg J L} (n : ℕ)
    (hr : G.Run img (.pair r x) inp j) (hr' : G.Run img (.pair r x) inp' j')
    (hs : R.SameShape inp inp') :
    ((n, [⊖ r, ⊕ .zk img j]) : Strand J L) = (n, [⊖ r, ⊕ .zk img j']) := by
  rw [R.proof_free hG hr hr' hs]

/-- **Refinement keeps the goal.** A guest `G'` that runs only as `G` does (its private
inputs read by `g`), and a verifier `Accepts'` that accepts only what `R`'s does (its
inputs read by `f`), and accepts what it admits (`Admits'`), give a refinement, with the
same claims and kernels, and the same shapes (through `g`). So soundness, truth,
completeness and zero knowledge hold for them.

Completeness is the one fact a lower layer proves again: its verifier is new.

Zero knowledge carries over because it compares two runs of the same guest: a guest
with fewer runs has fewer pairs to compare. -/
def Refinement.restrict (R : Refinement G Good KP Ap K A) {I' : Type} {G' : Guest J L I'}
    {A' : Type} (g : I' → I) (f : A' → A) (Accepts' : A' → List K.Stmt → Msg J L → Image → J → Prop)
    (runs : ∀ i w x j, G'.Run i w x j → G.Run i w (g x) j)
    (accepts : ∀ a shown sigs i j, Accepts' a shown sigs i j → R.Accepts (f a) shown sigs i j)
    (deps : ∀ x, G'.deps x = G.deps (g x))
    (Admits' : A' → Msg J L → Image → J → Prop)
    (complete : ∀ {a sigs i w x j}, Good i → G'.Run i w x (.jr j) → Admits' a sigs i j →
      Accepts' a (R.claims i j) sigs i j) :
    Refinement G' Good KP Ap K A' where
  claims := R.claims
  base := R.base
  kernels := R.kernels
  Accepts := Accepts'
  owner := R.owner
  uses := R.uses
  Admits := Admits'
  SameShape x x' := R.SameShape (g x) (g x')
  Sealed m k x x' := R.Sealed m k (g x) (g x')
  blind := R.blind
  accepts_claims ha hacc := R.accepts_claims ha (accepts _ _ _ _ _ hacc)
  accepts_approved ha hacc hv := R.accepts_approved ha (accepts _ _ _ _ _ hacc) (hv.mono runs)
  run_names_deps hG hr d hd := R.run_names_deps hG (runs _ _ _ _ hr) d (deps _ ▸ hd)
  admits_accepted := complete
  claims_checked hG hv := R.claims_checked hG (hv.mono runs)
  proof_free hG hr hr' hs := R.proof_free hG (runs _ _ _ _ hr) (runs _ _ _ _ hr') hs
  sealed_blind hG hr hr' hs := R.sealed_blind hG (runs _ _ _ _ hr) (runs _ _ _ _ hr') hs

namespace Properties

/-! ## Other properties: signatures and keys -/

/-- The key of an uncompromised principal is never seen. -/
theorem keys_secret (hE : Execution G Good KP Ap B) (a : Principal) (ha : ¬ KP a) :
    ¬ Seen B (.priv a) :=
  fun ⟨n, hn, h⟩ ↦ key_secret hE.1 hE.2 ha n hn h

/-- A signature of an uncompromised principal that is seen was approved by it. -/
theorem signatures_authentic (hE : Execution G Good KP Ap B) (a : Principal) (m : Msg J L)
    (ha : ¬ KP a) (hs : Seen B (.sig a m)) : Ap a m :=
  let ⟨_, hn, h⟩ := hs; sig_approved hE.1 hE.2 ha hn h

/-- **What a verifier receives is authentic.** The signatures a verifier in an execution
received are authentic: each signature in them by an uncompromised principal was
approved by that principal. -/
theorem received_authentic (hE : Execution G Good KP Ap B) (sigs : Msg J L) (i : Image) (j : J)
    (received : Received B sigs i j) : Authentic KP Ap sigs :=
  Abstract.received_authentic hE received

/-! ## Other properties: receipts and openings -/

/-- **P8 Composition: receipts are valid.** Every receipt seen in an execution, for any image, is valid:
a tree of runs of that image made it, on authentic signatures. Or the image is not good:
the attacker made it. -/
theorem receipts_valid (hE : Execution G Good KP Ap B) (i : Image) (j : Msg J L)
    (hs : Seen B (.zk i j)) : Valid G Good KP Ap i j :=
  let ⟨n, hn, h⟩ := hs; receipt_valid hE.1 hE.2 i n hn j h

/-- **An opening shows one part** (by construction of the roles). A run's seed is never
seen, and the key of part `k` of the run with seed `m` is seen only if an honest owner
opened that part.

`(m, k)` names one part only if no two runs share a seed: **each run needs a fresh
seed.** With a seed reused, part `k` of a later run has the key of part `k` of an
earlier one, and whoever had the earlier opening can confirm guesses about it. -/
theorem openings_show_one_part (hE : Execution G Good KP Ap B) :
    (∀ m, ¬ Seen B (.seed m)) ∧
    ∀ m k, Seen B (.sealKey m k) → ∃ i, (⟨(i, [⊕ .sealKey m k]), 0⟩ : Node (Strand J L)) ∈ B :=
  ⟨fun m ⟨n, hn, h⟩ ↦ seed_not_sent hE.1 hE.2 m n hn h,
    fun _ _ ⟨_, hn, h⟩ ↦ sealKey_opened hE.1 hE.2 hn h⟩

end Properties

end MarginModel.Abstract
