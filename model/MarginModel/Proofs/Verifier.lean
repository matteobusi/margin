/- Proofs: end-to-end soundness of the verifier. -/
module

public import MarginModel.Proofs.Truth

@[expose] public section

namespace MarginModel

variable {σ : Syntax}

open StrandsLean Node Bundle

variable {P : Params σ} {S : Semantics σ} {Good : Image → Prop} {GoodEnv : Hash → Prop} {KP : Principal → Prop}
  {Ap : Principal → Msg → Prop}
  {B : Bundle Strand} {run : Check → Prop}

/-- The entries a verifier trusts are correct: its pinned ones by A4, and the manifest's,
if it uses it, because Margin's uncompromised list key signed it. -/
theorem trusted_ok (hB : IsBundle B) (hS : BundleInSS B (Space (guestWith P Good run) KP Ap))
    {V : Policy} (lists : TrustedLists KP Ap Good GoodEnv V)
    {L : TrustLists} {sigs : Msg} {i : Image} {n0 : ℕ} {J : Journal}
    (hv : (⟨(n0, [⊖ sigs, ⊖ .zk i (.jr J)]), 1⟩ : Node Strand) ∈ B)
    (hsig : V.useManifest = true → Msg.sig V.listKey (.lists L) ⊏ sigs) :
    ListOK Good GoodEnv V.format ⟨0, 0, V.images L, V.envs L⟩ := by
  obtain ⟨hpin, hman⟩ := lists
  have hL : V.useManifest = true → ListOK Good GoodEnv V.format L := fun hu ↦
    (hman hu).2 L (sig_approved hB hS (hman hu).1 (first_mem hB hv Nat.one_pos) (hsig hu))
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

/-- **End-to-end soundness**, for an image that runs at least the needed checks and a
verifier that runs at least the needed ones. -/
theorem verifier_sound_with (hrun : ∀ c : Check, c.Needed → run c)
    (hB : IsBundle B) (hS : BundleInSS B (Space (guestWith P Good run) KP Ap))
    {V : Policy}
    (lists : TrustedLists KP Ap Good GoodEnv V)
    {L : TrustLists} {sigs : Msg} {i : Image} {n0 : ℕ} {J : Journal} {shown : List (Entry σ)}
    (hv : (⟨(n0, [⊖ sigs, ⊖ .zk i (.jr J)]), 1⟩ : Node Strand) ∈ B)
    (hacc : ∀ c : VCheck, c.Needed → c.holds P V L sigs i J shown) :
    Accepted ⟨P, Good, GoodEnv, KP, Ap, V⟩ i J shown := by
  have hok := trusted_ok hB hS lists hv (hacc .signed (by decide))
  have hfmt := hacc .formats (by decide)
  obtain ⟨⟨c, hck, hci, hst⟩, -⟩ := hacc .imageListed (by decide)
  have hG : Good i := hci ▸ hok.1 _ hck hst (hfmt.1 _ hck hci)
  obtain ⟨⟨e, hel, he, hest, -⟩, -⟩ := hacc .envListed (by decide)
  have hGE : GoodEnv J.env := he ▸ hok.2 _ hel hest (hfmt.2 _ hel he)
  have hself : J.self = i := hacc .selfId (by decide)
  have hpub : J.isPublic = true := hacc .isPublic (by decide)
  -- the abstract property, with the guest's invariant
  obtain ⟨hfinal, htree⟩ :=
    accepted_inv ⟨hB, hS⟩ (guest_preserves hrun) hG ⟨n0, hv⟩ J rfl hself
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

/-- **Published theorems hold**, read as a reader reads them, if meaning is local, kernels
resolve names and are sound, and correct environments state only true things. -/
theorem shown_holds (hrun : ∀ c : Check, c.Needed → run c)
    (hB : IsBundle B) (hS : BundleInSS B (Space (guestWith P Good run) KP Ap))
    {V : Policy}
    (lists : TrustedLists KP Ap Good GoodEnv V)
    {Sound : Kernel → Prop} (hpol : SoundPolicy V Sound) (hloc : S.Local)
    (hres : KernelsResolve P Sound) (hsound : KernelsSound P S Sound)
    (henv : EnvsCorrect P S GoodEnv)
    {L : TrustLists} {sigs : Msg} {i : Image} {n0 : ℕ} {J : Journal} {shown : List (Entry σ)}
    (hv : (⟨(n0, [⊖ sigs, ⊖ .zk i (.jr J)]), 1⟩ : Node Strand) ∈ B)
    (hacc : ∀ c : VCheck, c.Needed → c.holds P V L sigs i J shown) :
    ∀ e ∈ shown, S.Holds (readerMeaning P J.env shown) e := by
  have hA := verifier_sound_with hrun hB hS lists hv hacc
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
