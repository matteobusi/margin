/- Proofs: end-to-end soundness of the verifier. -/
module

public import MarginModel.Proofs.Truth

@[expose] public section

namespace MarginModel

variable {σ : Syntax}

open StrandsLean Node Bundle

variable {P : Params σ} {S : Semantics σ} {Good GoodEnv : ℕ → Prop} {KP : ℕ → Prop}
  {Ap : ℕ → Msg → Prop}
  {B : Bundle Strand} {run : Check → Prop}

/-- **End-to-end soundness**, for an image that runs at least the needed checks and a
verifier that runs at least the needed ones. -/
theorem verifier_sound_with (hrun : ∀ c : Check, c.Needed → run c)
    (hB : IsBundle B) (hS : BundleInSS B (Space (guestWith P Good run) KP Ap))
    {V : Policy}
    (hthr : ∀ S : List ℕ, S.Nodup → S ⊆ V.signers → (∀ s ∈ S, KP s) → S.length < V.threshold)
    (hsign : ∀ s L, s ∈ V.signers → Ap s (.lists L) → ListOK Good GoodEnv V.format L)
    {L : TrustLists} {sigs : Msg} {i n0 : ℕ} {J : Journal} {shown : List (Entry σ)}
    (hv : (⟨(n0, [⊖ sigs, ⊖ .zk i (.jr J)]), 1⟩ : Node Strand) ∈ B)
    (hacc : ∀ c : VCheck, c.Needed → c.holds P V L sigs i J shown) :
    Accepted P Good GoodEnv KP Ap V i J shown := by
  obtain ⟨S, hnd, hlen, hsub, hsigs⟩ := hacc .signed (by decide)
  -- one of the signers is honest
  obtain ⟨s, hsS, hs⟩ : ∃ s ∈ S, ¬ KP s := by
    by_contra h
    push Not at h
    exact absurd (hthr S hnd hsub h) (by omega)
  have h0 := first_mem hB hv Nat.one_pos
  have hok := hsign s L (hsub hsS) (sig_approved hB hS hs h0 (hsigs s hsS))
  have hfmt := hacc .formats (by decide)
  obtain ⟨c, hck, hci, hst⟩ := hacc .imageListed (by decide)
  have hG : Good i := hci ▸ hok.1 _ hck hst (hfmt.1 _ hck hci)
  obtain ⟨e, hel, he, hest, -⟩ := hacc .envListed (by decide)
  have hGE : GoodEnv J.env := he ▸ hok.2 _ hel hest (hfmt.2 _ hel he)
  have hval := receipt_valid hB hS i _ hv (.jr J) (sub_refl _)
  have hself : J.self = i := hacc .selfId (by decide)
  have hpub : J.isPublic = true := hacc .isPublic (by decide)
  obtain ⟨inp, w, rfl, hc, hrunok, huses⟩ :=
    tree_ok hG hrun hval _ rfl hself _ (fun _ h ↦ h)
  have hc' : ∀ c : Check, c.Needed → c.holds P w inp := fun c h ↦ hc c (hrun c h)
  have hroot := hacc .allLeaves (by decide)
  refine ⟨hG, hGE, final_approved hG hrun hval hpub, huses,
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
    (hthr : ∀ S : List ℕ, S.Nodup → S ⊆ V.signers → (∀ s ∈ S, KP s) → S.length < V.threshold)
    (hsign : ∀ s L, s ∈ V.signers → Ap s (.lists L) → ListOK Good GoodEnv V.format L)
    {Sound : ℕ → Prop} (hpol : SoundPolicy V Sound) (hloc : S.Local)
    (hres : KernelsResolve P Sound) (hsound : KernelsSound P S Sound)
    (henv : EnvsCorrect P S GoodEnv)
    {L : TrustLists} {sigs : Msg} {i n0 : ℕ} {J : Journal} {shown : List (Entry σ)}
    (hv : (⟨(n0, [⊖ sigs, ⊖ .zk i (.jr J)]), 1⟩ : Node Strand) ∈ B)
    (hacc : ∀ c : VCheck, c.Needed → c.holds P V L sigs i J shown) :
    ∀ e ∈ shown, S.Holds (readerMeaning P J.env shown) e := by
  have hA := verifier_sound_with hrun hB hS hthr hsign hv hacc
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
