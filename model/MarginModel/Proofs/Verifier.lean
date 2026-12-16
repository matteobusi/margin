/- Proofs: end-to-end soundness of the verifier. -/
import MarginModel.Proofs.Truth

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
    (hsign : ∀ s L, s ∈ V.signers → Ap s (.lists L) → ListOK Good GoodEnv L)
    {L : TrustLists} {sigs : Msg} {i n0 : ℕ} {J : Journal} {shown : List (Shown σ)}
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
  obtain ⟨ks, hck⟩ := hacc .imageListed (by decide)
  have hG : Good i := hok.1 _ hck
  have hval := receipt_valid hB hS i _ hv (.jr J) (sub_refl _)
  have hself : J.self = i := hacc .selfId (by decide)
  have hpub : J.isPublic = true := hacc .isPublic (by decide)
  obtain ⟨inp, w, rfl, hc, hrunok, huses⟩ :=
    tree_ok hG hrun hval _ rfl hself _ (fun _ h ↦ h)
  have hc' : ∀ c : Check, c.Needed → c.holds P w inp := fun c h ↦ hc c (hrun c h)
  have hall := hacc .allLeaves (by decide)
  have hdist := hacc .distinct (by decide)
  have hroot := hacc .onRoot (by decide)
  obtain ⟨hsound, hcomplete⟩ := shown_exact hpub hall hdist hroot
  refine ⟨hG, hok.2 _ (hacc .envListed (by decide)), final_approved hG hrun hval hpub, huses,
    hacc .policy (by decide), inp, rfl, hrunok, hsound, hcomplete, ?_⟩
  rintro Sound ⟨c, hc, hcs⟩ hres hcl
  obtain ⟨k, hkc, hk⟩ := hacc .policy (by decide) c hc
  exact final_meaning hc' hpub hres hk (hcs k hkc) hrunok.pool_fresh
    (hok.2 _ (hacc .envListed (by decide))) hcl hall hdist hroot

/-- **Published theorems hold**, read as a reader reads them, if meaning is local, kernels
resolve names and are sound, and correct environments state only true things. -/
theorem shown_holds (hrun : ∀ c : Check, c.Needed → run c)
    (hB : IsBundle B) (hS : BundleInSS B (Space (guestWith P Good run) KP Ap))
    {V : Policy}
    (hthr : ∀ S : List ℕ, S.Nodup → S ⊆ V.signers → (∀ s ∈ S, KP s) → S.length < V.threshold)
    (hsign : ∀ s L, s ∈ V.signers → Ap s (.lists L) → ListOK Good GoodEnv L)
    {Sound : ℕ → Prop} (hpol : SoundPolicy V Sound) (hloc : S.Local)
    (hres : KernelsResolve P Sound) (hsound : KernelsSound P S Sound)
    (henv : EnvsCorrect P S GoodEnv)
    {L : TrustLists} {sigs : Msg} {i n0 : ℕ} {J : Journal} {shown : List (Shown σ)}
    (hv : (⟨(n0, [⊖ sigs, ⊖ .zk i (.jr J)]), 1⟩ : Node Strand) ∈ B)
    (hacc : ∀ c : VCheck, c.Needed → c.holds P V L sigs i J shown) :
    ∀ e ∈ shown, S.Holds (readerMeaning P J.env (shown.map (·.1))) e.1 := by
  have hA := verifier_sound_with hrun hB hS hthr hsign hv hacc
  obtain ⟨inp, rfl, hrunok, hsnd, -, hmean⟩ := hA.final_run
  have hsame := hmean Sound hpol hres henv.closed
  obtain ⟨c, hc, hcs⟩ := hpol
  obtain ⟨k, hkc, hk⟩ := hA.policy c hc
  have hpool := (hrunok.facts hres hk (hcs k hkc)).2.2.2
  have hall := runOK_holds hloc hres hsound henv hA.good_env hk (hcs k hkc) hrunok
  intro e he
  obtain ⟨q, hq, h⟩ := hsnd e he
  have hin : e.1 ∈ shown.map (·.1) := List.mem_map_of_mem he
  refine hloc _ _ _ (fun n hn ↦ (hsame.read _ hin n (.inr hn)).symm) ?_
  rw [h]
  exact hall q (hpool hq) (hrunok.pool_axioms q (hpool hq))

end MarginModel
