/-
# Layer 2 refines layer 1

The whole link between the two layers. Layer 1's parameters, for Margin:

* statements are entries (`Entry σ`), and they hold if `ShownTrue`: **the one definition
  here to check**, since layer 1's goal is about it;
* the guest is `guest`, the good images and the rest are those of a setting `X`;
* the verifier accepts if its checks hold (`VCheck.holds`), on its trust lists.

`margin` is the refinement. `marginNeeded`, with only the checks the proof needs, is a
step to it. The assumptions can all hold (`Sanity.toy_assumptions`), so `ShownTrue` is not
true just because no setting meets them.
-/
module

public import MarginModel.Spec.Proofs.Verifier

@[expose] public section

namespace MarginModel

open Abstract

variable {σ : Syntax}

/-- **What it is for statements to hold, in layer 2.** Every shown statement is true, its
names read as a reader reads them (`readerMeaning`: as declarations of the journal's
environment, or as other shown statements). True for every way of giving meaning to
statements (`S`) and every set of kernels taken as sound (`Sound`) for which all the
assumptions hold (`Assumptions`). -/
def ShownTrue (X : Setting σ) (J : Journal) (shown : List (Entry σ)) : Prop :=
  ∀ (S : Semantics σ) (Sound : Kernel → Prop), Assumptions X S Sound →
    ∀ e ∈ shown, S.Holds (readerMeaning X.P J.env shown) e

/-- **Margin refines the protocol**, with only the checks the proof needs: an image that
runs them, and a verifier that runs them on its trust lists. -/
def marginNeeded (X : Setting σ) :
    Refinement (guestWith X.P X.Good Check.Needed) X.Good X.KP X.Ap (ShownTrue X) TrustLists where
  Accepts L shown sigs i J := ∀ c : VCheck, c.Needed → c.holds X.P X.V L sigs i J shown
  sound hE _ _ _ _ _ received hacc _ _ A :=
    accepted_true A (received_accepted (fun _ h ↦ h) A.lists hE received hacc)

/-- **Margin refines the protocol**, with every check: Margin's image (`guest`) runs only
as one with the needed checks does, and its verifier (`VAccepts`) accepts only what one
with the needed checks accepts. -/
def margin (X : Setting σ) :
    Refinement (guest X.P X.Good) X.Good X.KP X.Ap (ShownTrue X) TrustLists :=
  (marginNeeded X).restrict id (fun L shown sigs i J ↦ VAccepts X.P X.V L sigs i J shown)
    (fun _ _ _ h ↦ ⟨h.1, fun hi ↦
      let ⟨J, hj, inp, hJ, hc⟩ := h.2 hi; ⟨J, hj, inp, hJ, fun c _ ↦ hc c trivial⟩⟩)
    (fun _ _ _ _ _ h c _ ↦ h c)

end MarginModel
