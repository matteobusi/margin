/-
# Layer 1: what is proved

**Every guarantee of the model is here.** Lower layers only fill in `Refinement` and
prove its facts; what else they hold is listed in the README as checks of the design or
as steps of proofs, not as guarantees.

For every refinement (`Refinement`, in `Protocol.lean`) and every execution:

* **P1 Soundness** (`Refinement.soundness`): if a verifier accepts a receipt it received,
  the receipt is of a good image and lists a kernel; the verifier is shown exactly what
  the receipt claims; and every kernel the receipt lists checked every statement of it,
  from the receipt's base.
* **P2 Truth** (`Refinement.truth`): so, if one of these kernels is sound and the base is
  true, every statement shown is true, for any notion of truth.
* **P3 Approval** (`Refinement.approval`): the receipt's owner approved publishing it, and
  every owner whose modules it says it uses approved citing them, unless compromised.
* **P4 Attribution** (`Refinement.attribution`): every owner whose journal is in the
  receipt's tree is named by the receipt. (An owner is what a journal says; P3 is what
  makes the named ones real.)
* **P5 Completeness** (`Refinement.completeness`): a verifier accepts
  every receipt of a run of a good image that it admits, shown all it claims.
* **P6 Zero knowledge** (`Refinement.zero_knowledge`): an honest prover sends the same
  message for all private inputs with the same view (`SameView`): whatever its proofs, no
  execution can tell them apart.
* **P7 Hiding** (`Refinement.hiding`): two runs that agree but for parts sealed under keys
  that nobody opens commit journals that look the same, for any notion of looking the
  same that satisfies A3 (`Refinement.KeysHide`), if nobody stole the run's seed. A
  stolen seed exposes the runs with that seed, and no others. (P7 says nothing about
  hiding a part from some, once it is opened to others.)
* **Refinement keeps P1–P7** (`Refinement.restrict`): a layer with fewer runs and fewer
  acceptances than a refinement, which accepts what it admits, is a refinement, with the
  same claims, kernels, owners, views and seals; so all of the above hold for it too.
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

/-- **P1 Soundness.** In every execution, if a verifier accepts a receipt it received: the
image is good; the receipt lists at least one kernel; the verifier is shown exactly the
statements the receipt claims; and every kernel the receipt lists checked each of them,
from the receipt's base.

Why: the signatures it received are authentic (A2), so it accepts only statements that a
receipt of a good image claims (`accepts_claims`); a receipt of a good image that is seen was
made by a tree of runs (A1, `receipts_valid`); and such a receipt claims only checked
statements (`claims_checked`). -/
theorem Refinement.soundness (R : Refinement G Good KP Ap K A) (hE : Execution G Good KP Ap B)
    {a : A} {shown : List K.Stmt} {sigs : Msg J L} {i : Image} {j : J}
    (received : Received B sigs i j) (hacc : R.Accepts a shown sigs i j) :
    Good i ∧ R.kernels j ≠ [] ∧ shown = R.claims i j ∧
      ∀ s ∈ shown, ∀ k ∈ R.kernels j, Checked K k (R.base j) s := by
  obtain ⟨hG, hne, hclaims⟩ := R.accepts_claims (received_authentic hE received) hacc
  obtain ⟨_, hn⟩ := received
  have hv := receipt_valid hE.1 hE.2 i _ hn (.jr j) (sub_refl _)
  exact ⟨hG, hne, hclaims, fun s hs ↦ R.claims_checked hG hv s (hclaims ▸ hs)⟩

/-- **P2 Truth.** In every execution, if a verifier accepts a receipt it received, every
statement it is shown holds, for any notion of truth `Holds` for which one kernel the
receipt lists is sound and the receipt's base is true. -/
theorem Refinement.truth (R : Refinement G Good KP Ap K A) (hE : Execution G Good KP Ap B)
    {a : A} {shown : List K.Stmt} {sigs : Msg J L} {i : Image} {j : J}
    (received : Received B sigs i j) (hacc : R.Accepts a shown sigs i j) {Holds : K.Stmt → Prop}
    (hk : ∃ k ∈ R.kernels j, K.Sound Holds k) (hb : ∀ b, R.base j b → Holds b) :
    ∀ s ∈ shown, Holds s := by
  obtain ⟨k, hkj, hks⟩ := hk
  exact fun s hs ↦ ((R.soundness hE received hacc).2.2.2 s hs k hkj).holds hks hb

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
`receipts_valid`), so `accepts_approved` applies; the approvals are signatures, which only their
owners make (A2). -/
theorem Refinement.approval (R : Refinement G Good KP Ap K A) (hE : Execution G Good KP Ap B)
    {a : A} {shown : List K.Stmt} {sigs : Msg J L} {i : Image} {j : J}
    (received : Received B sigs i j) (hacc : R.Accepts a shown sigs i j) :
    Approved KP Ap R.owner R.uses j := by
  have ha := received_authentic hE received
  obtain ⟨_, hn⟩ := received
  exact R.accepts_approved ha hacc (receipt_valid hE.1 hE.2 i _ hn (.jr j) (sub_refl _))

/-- **P4 Attribution.** Every journal in the tree of a journal of a good image has its owner,
and the owners of the modules it says it uses, among those the journal names. An owner
here is the one a journal names: anyone may run a good image on a module and name any
owner, but a journal that names another owner is used only with that owner's approval
(P3). -/
theorem Refinement.attribution (R : Refinement G Good KP Ap K A) {i : Image} (hG : Good i)
    {j d : J} (h : InTree G i j d) : owners R.owner R.uses d ⊆ owners R.owner R.uses j := by
  induction h with
  | dep hr hd => exact R.run_names_deps hG hr _ hd
  | step _ _ ih ih' => exact fun a ha ↦ ih (ih' ha)

/-- **P7 Hiding.** In an execution in which no owner opens the keys `sealKey m k`, `k ∈ ks`,
and the attacker does not steal seed `m` (other seeds may be stolen, and other parts
opened): two runs of a good image, with private inputs that agree but for parts sealed under
those keys, commit journals that look the same, for any notion of looking the same
(`LooksSame`) that satisfies A3 (`KeysHide`).

Why: nobody sees the keys (`openings_show_one_part`), and without them the two journals
are equal (`sealed_blind`). The witnesses may differ: the runs may use different
receipts. -/
theorem Refinement.hiding (R : Refinement G Good KP Ap K A) (hE : Execution G Good KP Ap B)
    {LooksSame : J → J → Prop} (a3 : R.KeysHide B LooksSame)
    {img : Image} (hG : Good img) {w w' : Msg J L} {inp inp' : I} {j j' : J} {m : ℕ} {ks : List ℕ}
    (hr : G.Run img w inp (.jr j)) (hr' : G.Run img w' inp' (.jr j'))
    (hs : R.Sealed m ks inp inp')
    (hclosed : ∀ k ∈ ks, ∀ n, (⟨(n, [⊕ .sealKey m k]), 0⟩ : Node (Strand J L)) ∉ B)
    (hkept : ∀ n, (⟨(n, [⊕ .seed m]), 0⟩ : Node (Strand J L)) ∉ B) :
    LooksSame j j' :=
  a3 m ks j j'
    (fun ⟨_, hn, h⟩ ↦ let ⟨n, hn'⟩ := seed_stolen hE.1 hE.2 hn h; hkept n hn')
    (fun k hk ⟨_, hn, h⟩ ↦ (sealKey_opened hE.1 hE.2 hn h).elim
      (fun ⟨n, hn'⟩ ↦ hclosed k hk n hn') (fun ⟨n, hn'⟩ ↦ hkept n hn'))
    (R.sealed_blind hG hr hr' hs)

/-- **P6 Zero knowledge.** An honest prover that runs a good image, having received `r`,
is the same strand for private inputs with the same view (`SameView`), whatever proofs
they hold, and whatever approvals `x`, `x'` it was given. So every execution with one is
an execution with the other, and no participant, the attacker included, can tell which
it used.

This is about the protocol: that receipts show only their journal is A1. -/
theorem Refinement.zero_knowledge (R : Refinement G Good KP Ap K A) {img : Image} (hG : Good img)
    {r x x' : Msg J L} {inp inp' : I} {j j' : Msg J L} (n : ℕ)
    (hr : G.Run img (.pair r x) inp j) (hr' : G.Run img (.pair r x') inp' j')
    (hs : R.SameView inp inp') :
    ((n, [⊖ r, ⊕ .zk img j]) : Strand J L) = (n, [⊖ r, ⊕ .zk img j']) := by
  rw [R.proof_free hG hr hr' hs]

/-- **Refinement keeps the goal.** A guest `G'` that runs only as `G` does (its private
inputs read by `g`), and a verifier `Accepts'` that accepts only what `R`'s does (its
inputs read by `f`), and accepts what it admits (`Admits'`), give a refinement, with the
same claims, kernels and owners, and the same views and seals (through `g`). So P1–P7
hold for them.

Completeness is the one fact a lower layer proves again: its verifier is new.

Zero knowledge and hiding carry over because they compare two runs of the same guest: a guest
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
  SameView x x' := R.SameView (g x) (g x')
  Sealed m ks x x' := R.Sealed m ks (g x) (g x')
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

/-- **P8 Composition: receipts are valid.** Every receipt seen in an execution, for any
image, is valid: a run of that image made it, on authentic signatures and on receipts that
are valid too, down to the leaves of a finite tree. Or the image is not good: the
attacker may have made it up. -/
theorem receipts_valid (hE : Execution G Good KP Ap B) (i : Image) (j : Msg J L)
    (hs : Seen B (.zk i j)) : Valid G Good KP Ap i j :=
  let ⟨n, hn, h⟩ := hs; receipt_valid hE.1 hE.2 i n hn j h

/-- **An opening shows one part, and a stolen seed one run** (by construction of the roles).
A run's seed is seen only if it was stolen. The key of part `k` of the run with seed `m`
is seen only if an honest owner opened that part, or seed `m` was stolen.

`(m, k)` names one part only if no two runs share a seed: **each run needs a fresh
seed.** With a seed reused, part `k` of a later run has the key of part `k` of an
earlier one, and whoever had the earlier opening can confirm guesses about it. -/
theorem openings_show_one_part (hE : Execution G Good KP Ap B) :
    (∀ m, Seen B (.seed m) → ∃ i, (⟨(i, [⊕ .seed m]), 0⟩ : Node (Strand J L)) ∈ B) ∧
    ∀ m k, Seen B (.sealKey m k) →
      (∃ i, (⟨(i, [⊕ .sealKey m k]), 0⟩ : Node (Strand J L)) ∈ B) ∨
        ∃ i, (⟨(i, [⊕ .seed m]), 0⟩ : Node (Strand J L)) ∈ B :=
  ⟨fun _ ⟨_, hn, h⟩ ↦ seed_stolen hE.1 hE.2 hn h,
    fun _ _ ⟨_, hn, h⟩ ↦ sealKey_opened hE.1 hE.2 hn h⟩

end Properties

end MarginModel.Abstract
