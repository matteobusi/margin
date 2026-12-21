/- Layer 2, proofs: what a verifier accepts is `Accepted` (`received_accepted`); it trusts
only good images and correct environments. -/
module

public import MarginModel.Spec.Proofs.Truth

@[expose] public section

namespace MarginModel

variable {σ : Syntax}

open StrandsLean Node Bundle

variable {P : Params σ} {S : Semantics σ} {Good : Image → Prop} {GoodEnv : Hash → Prop} {KP : Principal → Prop}
  {Ap : Principal → Msg → Prop}
  {B : Bundle Strand} {run : Check → Prop}

/-- The entries a verifier trusts are correct: its pinned ones by A6, and the manifest's,
if it uses it, because Margin's uncompromised list key signed it (its signatures are
authentic) and it is recent enough. -/
theorem trusted_ok {V : Policy} (lists : TrustedLists KP Ap Good GoodEnv V)
    {L : TrustLists} {sigs : Msg} (hauth : Authentic KP Ap sigs)
    (hsig : V.useManifest = true → Msg.sig V.listKey (.lists L) ⊏ sigs)
    (hrec : V.useManifest = true → V.minSeq ≤ L.sequence) :
    ListOK Good GoodEnv V.format ⟨0, 0, V.images L, V.envs L⟩ := by
  obtain ⟨hpin, hman⟩ := lists
  have hL : V.useManifest = true → ListOK Good GoodEnv V.format L := fun hu ↦
    (hman hu).2 L (hauth _ _ (hsig hu) (hman hu).1) (hrec hu)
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

/-- **The verifier trusts only good images**: under A6, with
authentic signatures, an accepted receipt is of a good image. -/
theorem accepts_good {V : Policy} (lists : TrustedLists KP Ap Good GoodEnv V)
    {L : TrustLists} {sigs : Msg} {i : Image} {J : Journal} {shown : List (Entry σ)}
    (hauth : Authentic KP Ap sigs)
    (hacc : ∀ c : VCheck, c.Needed → c.holds P V L sigs i J shown) : Good i := by
  have hok := trusted_ok lists hauth (hacc .signed (by decide)) (hacc .recent (by decide))
  have hfmt := hacc .formats (by decide)
  obtain ⟨⟨c, hck, hci, hst⟩, -⟩ := hacc .imageListed (by decide)
  exact hci ▸ hok.1 _ hck hst (hfmt.1 _ hck hci)

/-- **The verifier trusts only correct environments**: under A6, with authentic
signatures, an accepted receipt's environment is correct. -/
theorem accepts_goodEnv {V : Policy} (lists : TrustedLists KP Ap Good GoodEnv V)
    {L : TrustLists} {sigs : Msg} {i : Image} {J : Journal} {shown : List (Entry σ)}
    (hauth : Authentic KP Ap sigs)
    (hacc : ∀ c : VCheck, c.Needed → c.holds P V L sigs i J shown) : GoodEnv J.env := by
  have hok := trusted_ok lists hauth (hacc .signed (by decide)) (hacc .recent (by decide))
  have hfmt := hacc .formats (by decide)
  obtain ⟨⟨e, hel, he, hest, -⟩, -⟩ := hacc .envListed (by decide)
  exact he ▸ hok.2 _ hel hest (hfmt.2 _ hel he)

/-- **The invariant gives `Accepted`**, for an image that runs at
least the needed checks and a verifier that runs at least the needed ones. -/
theorem accepted_of_inv (hrun : ∀ c : Check, c.Needed → run c)
    {V : Policy} (lists : TrustedLists KP Ap Good GoodEnv V)
    {L : TrustLists} {sigs : Msg} {i : Image} {J : Journal} {shown : List (Entry σ)}
    (hauth : Authentic KP Ap sigs)
    (hacc : ∀ c : VCheck, c.Needed → c.holds P V L sigs i J shown)
    (hinv : GoodTree P run KP Ap i (.jr J)) :
    Accepted ⟨P, Good, GoodEnv, KP, Ap, V⟩ i J shown := by
  have hok := trusted_ok lists hauth (hacc .signed (by decide)) (hacc .recent (by decide))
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
  exact fun hcl ↦ final_meaning hc' hpub hrunok.pool_fresh hGE hcl hroot

/-- **What a verifier accepts is `Accepted`**, under A6: the signatures it received are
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

end MarginModel
