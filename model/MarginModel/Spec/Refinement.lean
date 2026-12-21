/-
# Layer 2 refines layer 1

Margin's protocol (`Data`, `Guest`, `Verifier`, `Meaning`) as a `Refinement` of the
abstract protocol (`Abstract/Protocol.lean`). This file is the whole link between the
two layers.

* Statements are entries (`Entry σ`). They hold (`ShownTrue`) if they are true in every
  semantics, and for every set of sound kernels, for which the assumptions hold. This is
  the only definition here that a reader must check: layer 1's goal is about it.
* `Accepts`: the verifier's checks (`VCheck.holds`), on its trust lists.

`marginNeeded` is the refinement with only the checks the proof needs; `margin`, with
every check, refines it (`Refinement.restrict`). The assumptions can hold
(`Sanity.toy_assumptions`), so `ShownTrue` is not true by having none.
-/
module

public import MarginModel.Spec.Proofs.Verifier

@[expose] public section

namespace MarginModel

open Abstract

variable {σ : Syntax}

/-- **What it is for statements to hold, in layer 2**: for every semantics `S` and set of
sound kernels `Sound` for which all the assumptions hold, every shown statement is true,
its names read as a reader reads them (`readerMeaning`: as declarations of the journal's
environment, or as other shown statements). -/
def ShownTrue (X : Setting σ) (J : Journal) (shown : List (Entry σ)) : Prop :=
  ∀ (S : Semantics σ) (Sound : Kernel → Prop), Assumptions X S Sound →
    ∀ e ∈ shown, S.Holds (readerMeaning X.P J.env shown) e

/-- **Margin refines the protocol**, with only the checks the proof needs: an image that
runs them, and a verifier that runs them on its trust lists. -/
def marginNeeded (X : Setting σ) :
    Refinement (guestWith X.P X.Good Check.Needed) X.KP X.Ap X.Good (ShownTrue X) TrustLists where
  Accepts L shown sigs i J := ∀ c : VCheck, c.Needed → c.holds X.P X.V L sigs i J shown
  attacker _ _ _ hi hj := ⟨hj, fun h ↦ absurd h hi⟩
  sound hE _ _ _ _ _ received hacc _ _ A :=
    accepted_true A (received_accepted (fun _ h ↦ h) A.lists hE received hacc)

/-- **Margin refines the protocol**, with every check: Margin's image (`guest`) runs only
as one with the needed checks does, and its verifier (`VAccepts`) accepts only what one
with the needed checks accepts. -/
def margin (X : Setting σ) :
    Refinement (guest X.P X.Good) X.KP X.Ap X.Good (ShownTrue X) TrustLists :=
  (marginNeeded X).restrict id (fun L shown sigs i J ↦ VAccepts X.P X.V L sigs i J shown)
    (fun _ _ _ h ↦ ⟨h.1, fun hi ↦
      let ⟨J, hj, inp, hJ, hc⟩ := h.2 hi; ⟨J, hj, inp, hJ, fun c _ ↦ hc c trivial⟩⟩)
    (fun _ _ _ hi hj ↦ ⟨hj, fun h ↦ absurd h hi⟩)
    (fun _ _ _ _ _ h c _ ↦ h c)

end MarginModel
