/-
# Layer 2 refines layer 1

The whole link between the two layers. For a setting `X`, under A4 (the trust lists the
verifier relies on are correct), layer 1's parameters are:

* the guest `guest` (A5), whose private input is an `Input`; two inputs have the same
  shape if they differ only in proofs (`SameShape`);
* the kernels `kernels`: a statement is an entry read in an environment, which a kernel
  checked if it accepted the module that declares it; the base is the environment's safe
  declarations with allowed axioms (`envBase`);
* a receipt claims the entries of its public leaves, read as a reader reads them
  (`claims`);
* the verifier is shown entries, read the same way (`shownStmts`), and accepts if its
  checks hold (`VAccepts`).

`margin` is the refinement, so layer 1's soundness and zero knowledge hold for Margin.
`marginNeeded`, with only the checks the proof needs, is a step to it.

**What soundness gives a reader** (`shown_true`): under all the assumptions, the shown
statements are true, read as a reader reads them (`ShownTrue`). This is where layer 1's
"checked" becomes "true": checked statements are true if the kernel is sound
(`checked_true`). The assumptions can all hold (`Sanity.toy_assumptions`), so `ShownTrue`
is not true just because no setting meets them.
-/
module

public import MarginModel.Spec.Proofs.Verifier
public import MarginModel.Spec.Proofs.Checked
public import MarginModel.Abstract.Properties

@[expose] public section

namespace MarginModel

open Abstract StrandsLean

variable {σ : Syntax}

/-- Entries `shown`, read in environment `e` as a reader reads them: as the environment's
declarations, or as other entries of `shown`. -/
noncomputable def shownStmts (P : Params σ) (e : Hash) (shown : List (Entry σ)) :
    List (kernels P).Stmt :=
  shown.map (close P e (readerMeaning P e shown))

/-- The verifier accepts only receipts of good images, and only statements they claim. -/
theorem accepts_claims {X : Setting σ} (lists : TrustedLists X.KP X.Ap X.Good X.GoodEnv X.V)
    {L : TrustLists} {sigs : Msg} {i : Image} {J : Journal} {shown : List (Entry σ)}
    (hauth : Authentic X.KP X.Ap sigs)
    (hacc : ∀ c : VCheck, c.Needed → c.holds X.P X.V L sigs i J shown) :
    X.Good i ∧ ∀ s ∈ shownStmts X.P J.env shown, s ∈ (claims X.P i J : List (kernels X.P).Stmt) := by
  refine ⟨accepts_good lists hauth hacc, fun s hs ↦ ?_⟩
  have hself : J.self = i := hacc .selfId (by decide)
  simp only [claims, hself, ↓reduceIte, ifaceOf_eq (hacc .allLeaves (by decide))]
  exact hs

/-- **Margin refines the protocol**, under A4, with only the checks the proof needs: an
image that runs them, and a verifier that runs them. -/
noncomputable def marginNeeded (X : Setting σ) (lists : TrustedLists X.KP X.Ap X.Good X.GoodEnv X.V) :
    Refinement (guestWith X.P X.Good Check.Needed) X.Good X.KP X.Ap (kernels X.P) TrustLists where
  claims := claims X.P
  base J := envBase X.P J.env
  kernels J := J.kernels
  Accepts L stmts sigs i J := ∃ shown, stmts = shownStmts X.P J.env shown ∧
    ∀ c : VCheck, c.Needed → c.holds X.P X.V L sigs i J shown
  SameShape := SameShape
  accepts hauth hacc :=
    let ⟨_, hs, hc⟩ := hacc
    hs ▸ accepts_claims lists hauth hc
  checked hG hv := runs_checked (fun _ h ↦ h) hG hv
  proof_free hG hr hr' hs := guest_proof_free hG hr hr' hs

/-- **Margin refines the protocol**, under A4, with every check: Margin's image (`guest`)
runs only as one with the needed checks does, and its verifier (`VAccepts`) accepts only
what one with the needed checks accepts. -/
noncomputable def margin (X : Setting σ) (lists : TrustedLists X.KP X.Ap X.Good X.GoodEnv X.V) :
    Refinement (guest X.P X.Good) X.Good X.KP X.Ap (kernels X.P) TrustLists :=
  (marginNeeded X lists).restrict id id
    (fun L stmts sigs i J ↦ ∃ shown, stmts = shownStmts X.P J.env shown ∧
      VAccepts X.P X.V L sigs i J shown)
    (fun _ _ _ _ h ↦ ⟨h.1, fun hi ↦ ⟨(h.2 hi).1, fun c _ ↦ (h.2 hi).2 c trivial⟩⟩)
    (fun _ _ _ _ _ ⟨shown, hs, h⟩ ↦ ⟨shown, hs, fun c _ ↦ h c⟩)

/-- **What it is for statements to hold, in layer 2.** Every shown statement is true, its
names read as a reader reads them (`readerMeaning`: as declarations of the journal's
environment, or as other shown statements). True for every way of giving meaning to
statements (`S`) and every set of kernels taken as sound (`Sound`) for which all the
assumptions hold (`Assumptions`). -/
def ShownTrue (X : Setting σ) (J : Journal) (shown : List (Entry σ)) : Prop :=
  ∀ (S : Semantics σ) (Sound : Kernel → Prop), Assumptions X S Sound →
    ∀ e ∈ shown, S.Holds (readerMeaning X.P J.env shown) e

variable {B : Bundle Strand}

/-- **What soundness gives a reader**, for an image that runs at least the needed checks
and a verifier that runs at least the needed ones: if a verifier accepts, the shown
statements are true. Layer 1's soundness says each was checked by every kernel the
journal lists; the policy makes one of them sound (A7); and checked statements are true
(`checked_true`). -/
theorem shown_true_needed (X : Setting σ)
    (hE : Execution (guestWith X.P X.Good Check.Needed) X.Good X.KP X.Ap B) {L : TrustLists}
    {sigs : Msg} {i : Image} {J : Journal} {shown : List (Entry σ)} (received : Received B sigs i J)
    (hacc : ∀ c : VCheck, c.Needed → c.holds X.P X.V L sigs i J shown) : ShownTrue X J shown := by
  intro S Sound A e he
  have hchk := (marginNeeded X A.lists).sound hE received ⟨shown, rfl, hacc⟩
  obtain ⟨c, hc, hcs⟩ := A.sound_policy
  obtain ⟨k, hkc, hk⟩ := hacc .policy (by decide) c hc
  have hge := accepts_goodEnv A.lists (received_authentic hE received) hacc
  exact shown_holds A.meaning_local A.envs_correct.closed hge
    (checked_true A.meaning_local A.envs_correct A.kernels_sound hge (hcs k hkc)
      (hchk _ (List.mem_map_of_mem he) k hk) rfl)

/-- **What soundness gives a reader**: if a verifier accepts, the shown statements are
true. -/
theorem shown_true (X : Setting σ) (hE : Execution (guest X.P X.Good) X.Good X.KP X.Ap B)
    {L : TrustLists} {sigs : Msg} {i : Image} {J : Journal} {shown : List (Entry σ)}
    (received : Received B sigs i J) (hacc : VAccepts X.P X.V L sigs i J shown) :
    ShownTrue X J shown :=
  shown_true_needed X (hE.mono (g := id) fun _ _ _ _ (h : (guest X.P X.Good).Run _ _ _ _) ↦
      ⟨h.1, fun hi ↦ ⟨(h.2 hi).1, fun c _ ↦ (h.2 hi).2 c trivial⟩⟩)
    received fun c _ ↦ hacc c

end MarginModel
