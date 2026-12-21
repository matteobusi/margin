/-
# Layer 2 refines layer 1

Margin's protocol (`Data`, `Guest`, `Verifier`, `Meaning`) as a `Refinement` of the
abstract protocol (`Abstract/Protocol.lean`). This file is the whole link between the
two layers: the choices below, and the three obligations, proved in `Proofs/`. Every
property of `Properties.lean` is layer 1's `accepted_goal` for these refinements.

* `Good`: the images `X.Good` (builds of Margin's guest); `Inv`: `GoodTree`.
* `Accepts`: `VCheck.holds`, on the verifier's trust lists and published leaves (`VInput`).
* `Goal`: `Accepted`, and, under the assumptions, published statements are true.

`marginNeeded` is the refinement with only the checks the properties need; `margin`,
with every check, refines it (`Refinement.restrict`).
-/
module

public import MarginModel.Spec.Proofs.Verifier

@[expose] public section

namespace MarginModel

open Abstract

variable {σ : Syntax}

/-- What a layer-2 verifier works on besides what it receives: the trust lists `L`
(the manifest) and the published leaves `shown`. -/
structure VInput (σ : Syntax) where
  L : TrustLists
  shown : List (Entry σ)

/-- **Layer 2's goal**: what an accepted receipt of image `i` with journal `J` and
published leaves `shown` gives. `Accepted` (A4 only); and, for every semantics and set of
sound kernels for which all the assumptions hold, the published statements are true. -/
def Goal (X : Setting σ) (i : Image) (J : Journal) (shown : List (Entry σ)) : Prop :=
  Accepted X i J shown ∧ ∀ (S : Semantics σ) (Sound : Kernel → Prop), Assumptions X S Sound →
    ∀ e ∈ shown, S.Holds (readerMeaning X.P J.env shown) e

/-- **Margin refines the protocol**, with only the checks the properties need, under A4
(`lists`). -/
def marginNeeded (X : Setting σ) (lists : TrustedLists X.KP X.Ap X.Good X.GoodEnv X.V) :
    Refinement (guestWith X.P X.Good Check.Needed) X.KP X.Ap (VInput σ) where
  Good := X.Good
  Inv := GoodTree X.P Check.Needed X.KP X.Ap
  Accepts v sigs i J := ∀ c : VCheck, c.Needed → c.holds X.P X.V v.L sigs i J v.shown
  Goal v i J := Goal X i J v.shown
  guest := guest_preserves fun _ h ↦ h
  trusts _ _ _ _ hacc hauth := accepts_good lists hauth hacc
  goal _ _ _ _ hacc hauth hinv :=
    have hA := accepted_of_inv (fun _ h ↦ h) lists hauth hacc hinv
    ⟨hA, fun _ _ A ↦ accepted_true A hA⟩

/-- **Margin refines the protocol**, with every check: Margin's image (`guest`) runs only
as one with the needed checks does, and its verifier (`VAccepts`) accepts only what one
with the needed checks accepts. -/
def margin (X : Setting σ) (lists : TrustedLists X.KP X.Ap X.Good X.GoodEnv X.V) :
    Refinement (guest X.P X.Good) X.KP X.Ap (VInput σ) :=
  (marginNeeded X lists).restrict id (fun v sigs i J ↦ VAccepts X.P X.V v.L sigs i J v.shown)
    (fun _ _ _ _ h ↦ ⟨h.1, fun hi ↦
      let ⟨J, hj, inp, hJ, hc⟩ := h.2 hi; ⟨J, hj, inp, hJ, fun c _ ↦ hc c trivial⟩⟩)
    (fun _ _ _ _ h c _ ↦ h c)

end MarginModel
