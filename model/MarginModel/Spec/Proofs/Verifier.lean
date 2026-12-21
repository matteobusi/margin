/- Layer 2, proofs: what a verifier accepts is `Accepted` (`received_accepted`), and what is
`Accepted` is true (`accepted_true`): together, layer 1's goal for Margin. -/
module

public import MarginModel.Spec.Proofs.Truth

@[expose] public section

namespace MarginModel

variable {σ : Syntax}

open StrandsLean Node Bundle

variable {P : Params σ} {S : Semantics σ} {Good : Image → Prop} {GoodEnv : Hash → Prop} {KP : Principal → Prop}
  {Ap : Principal → Msg → Prop}
  {B : Bundle Strand} {run : Check → Prop}

/-- The entries a verifier trusts are correct: its pinned ones by A4, and the manifest's,
if it uses it, because Margin's uncompromised list key signed it (its signatures are
authentic). -/
theorem trusted_ok {V : Policy} (lists : TrustedLists KP Ap Good GoodEnv V)
    {L : TrustLists} {sigs : Msg} (hauth : Authentic KP Ap sigs)
    (hsig : V.useManifest = true → Msg.sig V.listKey (.lists L) ⊏ sigs) :
    ListOK Good GoodEnv V.format ⟨0, 0, V.images L, V.envs L⟩ := by
  obtain ⟨hpin, hman⟩ := lists
  have hL : V.useManifest = true → ListOK Good GoodEnv V.format L := fun hu ↦
    (hman hu).2 L (hauth _ _ (hsig hu) (hman hu).1)
  constructor
  · intro c hc hst hf
    simp only [Policy.images, List.mem_append] at hc
    rcases hc with hc | hc
    · exact hpin.1 c hc hst hf
    · split at hc
      · exact (hL ‹_›).1 c (List.mem_filter.1 hc).1 hst hf
      · simp at hc
  · intro e he hst hf
    simp only [Policy.envs, List.mem_append] at he
    rcases he with he | he
    · exact hpin.2 e he hst hf
    · split at he
      · exact (hL ‹_›).2 e (List.mem_filter.1 he).1 hst hf
      · simp at he

/-- **The verifier trusts only good images**: under A4, with
authentic signatures, an accepted receipt is of a good image. -/
theorem accepts_good {V : Policy} (lists : TrustedLists KP Ap Good GoodEnv V)
    {L : TrustLists} {sigs : Msg} {i : Image} {J : Journal} {shown : List (Entry σ)}
    (hauth : Authentic KP Ap sigs)
    (hacc : ∀ c : VCheck, c.Needed → c.holds P V L sigs i J shown) : Good i := by
  have hok := trusted_ok lists hauth (hacc .signed (by decide))
  have hfmt := hacc .formats (by decide)
  obtain ⟨⟨c, hck, hci, hst⟩, -⟩ := hacc .imageListed (by decide)
  exact hci ▸ hok.1 _ hck hst (hfmt.1 _ hck hci)

/-- **The invariant gives `Accepted`**, for an image that runs at
least the needed checks and a verifier that runs at least the needed ones. -/
theorem accepted_of_inv (hrun : ∀ c : Check, c.Needed → run c)
    {V : Policy} (lists : TrustedLists KP Ap Good GoodEnv V)
    {L : TrustLists} {sigs : Msg} {i : Image} {J : Journal} {shown : List (Entry σ)}
    (hauth : Authentic KP Ap sigs)
    (hacc : ∀ c : VCheck, c.Needed → c.holds P V L sigs i J shown)
    (hinv : GoodTree P run KP Ap i (.jr J)) :
    Accepted ⟨P, Good, GoodEnv, KP, Ap, V⟩ i J shown := by
  have hok := trusted_ok lists hauth (hacc .signed (by decide))
  have hfmt := hacc .formats (by decide)
  have hG : Good i := accepts_good lists hauth hacc
  obtain ⟨⟨e, hel, he, hest, -⟩, -⟩ := hacc .envListed (by decide)
  have hGE : GoodEnv J.env := he ▸ hok.2 _ hel hest (hfmt.2 _ hel he)
  have hself : J.self = i := hacc .selfId (by decide)
  have hpub : J.isPublic = true := hacc .isPublic (by decide)
  obtain ⟨hfinal, htree⟩ := hinv J rfl hself
  obtain ⟨inp, w, rfl, hc, hrunok, huses⟩ := htree _ (fun _ h ↦ h)
  have hc' : ∀ c : Check, c.Needed → c.holds P w inp := fun c h ↦ hc c (hrun c h)
  have hroot := hacc .allLeaves (by decide)
  refine ⟨hG, hGE, hfinal hpub, huses,
    fun x hx ↦ hrunok.pool_axioms x (hrunok.iface_pool (shown_exact hpub hroot ▸ hx)),
    hacc .policy (by decide), inp, rfl, hrunok, fun _ h ↦ owners_listed h,
    shown_exact hpub hroot, ?_⟩
  rintro Sound ⟨c, hc, hcs⟩ hres hcl
  obtain ⟨k, hkc, hk⟩ := hacc .policy (by decide) c hc
  exact final_meaning hc' hpub hres hk (hcs k hkc) hrunok.pool_fresh hGE hcl hroot

/-- **What a verifier accepts is `Accepted`**, under A4: the signatures it received are
authentic, so it trusts only a good image (`accepts_good`), whose journal keeps
`GoodTree` (`received_inv`), which gives `Accepted` (`accepted_of_inv`). For an image
that runs at least the needed checks and a verifier that runs at least the needed ones. -/
theorem received_accepted (hrun : ∀ c : Check, c.Needed → run c) {V : Policy}
    (lists : TrustedLists KP Ap Good GoodEnv V) (hE : Execution (guestWith P Good run) Good KP Ap B)
    {L : TrustLists} {sigs : Msg} {i : Image} {J : Journal} {shown : List (Entry σ)}
    (received : Received B sigs i J)
    (hacc : ∀ c : VCheck, c.Needed → c.holds P V L sigs i J shown) :
    Accepted ⟨P, Good, GoodEnv, KP, Ap, V⟩ i J shown :=
  have hauth := received_authentic hE received
  accepted_of_inv hrun lists hauth hacc
    (received_inv hE (guest_preserves hrun) (accepts_good lists hauth hacc) received)

/-- **What is accepted is true**: published theorems hold, read as a reader reads them,
under the assumptions about the setting. -/
theorem accepted_true {X : Setting σ} {Sound : Kernel → Prop} (A : Assumptions X S Sound)
    {i : Image} {J : Journal} {shown : List (Entry σ)} (hA : Accepted X i J shown) :
    ∀ e ∈ shown, S.Holds (readerMeaning X.P J.env shown) e := by
  have hpol := A.sound_policy
  have hloc := A.meaning_local
  have hres := A.kernels_resolve
  have hsound := A.kernels_sound
  have henv := A.envs_correct
  obtain ⟨inp, rfl, hrunok, -, rfl, hmean⟩ := hA.final_run
  have hsame := hmean Sound hpol hres henv.closed
  obtain ⟨c, hc, hcs⟩ := hpol
  obtain ⟨k, hkc, hk⟩ := hA.policy c hc
  have hpool := (hrunok.facts hres hk (hcs k hkc)).2.2.2
  have hall := runOK_holds hloc hres hsound henv hA.good_env hk (hcs k hkc) hrunok
  intro e he
  refine hloc _ _ _ (fun n hn ↦ (hsame.read _ he n (.inr hn)).symm) ?_
  exact hall e (hpool he) (hrunok.pool_axioms e (hpool he))

end MarginModel
