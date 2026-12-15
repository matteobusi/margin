/- Proofs: end-to-end soundness of the verifier. -/
import MarginModel.Proofs.Meaning

namespace MarginModel

open StrandsLean Node Bundle

variable {P : Params} {Good GoodEnv : ℕ → Prop} {KP : ℕ → Prop} {Ap : ℕ → Msg → Prop}
  {B : Bundle Strand} {run : Check → Prop}

/-- **End-to-end soundness**, for an image that runs at least the needed checks and a
verifier that runs at least the needed ones. -/
theorem verifier_sound_with (hrun : ∀ c : Check, c.Needed → run c)
    (hB : IsBundle B) (hS : BundleInSS B (Space (guestWith P Good run) KP Ap))
    {V : Policy}
    (hthr : ∀ S : List ℕ, S.Nodup → S ⊆ V.signers → (∀ s ∈ S, KP s) → S.length < V.threshold)
    (hsign : ∀ s L, s ∈ V.signers → Ap s (.lists L) → ListOK Good GoodEnv L)
    {L : TrustLists} {sigs : Msg} {i n0 : ℕ} {J : Journal} {shown : List Shown}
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
  exact ⟨hG, hok.2 _ (hacc .envListed (by decide)), final_approved hG hrun hval hpub, huses,
    hacc .policy (by decide), hc' .kernelsNonempty (by decide), inp, rfl, hrunok, hsound,
    hcomplete, hc' .ifaceInPool (by decide), fun hres ↦ final_meaning hc' hpub hres hall hdist hroot⟩

/-- Every declaration of a good run has a true statement, if kernels are sound, the
environment is correct, and `Ks` is not empty. -/
theorem runOK_true {T : ℕ → Prop} (hsound : KernelsSound P T) (henv : EnvsTrue P GoodEnv T)
    {i e : ℕ} {Ks : List ℕ} (hge : GoodEnv e) (hKs : Ks ≠ []) {inp : Input}
    (h : RunOK P i KP Ap e Ks inp) : ∀ p ∈ inp.pool, T p.1.stmt := by
  induction h with
  | mk inp below _ _ henvd hacc hax _ _ _ hopen ih =>
    have hctx : ∀ y ∈ inp.context, T y.stmt := by
      intro y hy
      simp only [Input.context, List.mem_append, List.mem_map] at hy
      rcases hy with ⟨d, hd, rfl⟩ | ⟨o, ho, rfl⟩
      · exact henv e d.name d hge (henvd d hd)
      · obtain ⟨hod, f, hf⟩ := hopen o ho
        exact ih o.dep hod _ hf
    obtain ⟨k, hk⟩ := List.exists_mem_of_ne_nil _ hKs
    have huser := hsound k _ _ (hacc k hk) hctx
    intro p hp
    simp only [Input.pool, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨o, ho, rfl⟩ | ⟨d, hd, rfl⟩
    · exact hctx _ (List.mem_append_right _ (List.mem_map_of_mem ho))
    · exact huser d hd (hax d hd)

/-- **Published theorems are true**, if kernels are sound and correct environments have
only true statements. -/
theorem shown_true (hrun : ∀ c : Check, c.Needed → run c)
    (hB : IsBundle B) (hS : BundleInSS B (Space (guestWith P Good run) KP Ap))
    {V : Policy}
    (hthr : ∀ S : List ℕ, S.Nodup → S ⊆ V.signers → (∀ s ∈ S, KP s) → S.length < V.threshold)
    (hsign : ∀ s L, s ∈ V.signers → Ap s (.lists L) → ListOK Good GoodEnv L)
    {T : ℕ → Prop} (hsound : KernelsSound P T) (henv : EnvsTrue P GoodEnv T)
    {L : TrustLists} {sigs : Msg} {i n0 : ℕ} {J : Journal} {shown : List Shown}
    (hv : (⟨(n0, [⊖ sigs, ⊖ .zk i (.jr J)]), 1⟩ : Node Strand) ∈ B)
    (hacc : ∀ c : VCheck, c.Needed → c.holds P V L sigs i J shown) :
    ∀ e ∈ shown, T e.1.stmt := by
  have hA := verifier_sound_with hrun hB hS hthr hsign hv hacc
  obtain ⟨inp, rfl, hrunok, hsnd, -, hpool', -⟩ := hA.final_run
  have hpool := runOK_true hsound henv hA.good_env hA.kernels_nonempty hrunok
  intro e he
  obtain ⟨q, hq, h⟩ := hsnd e he
  rw [h, meaning_stmt]
  exact hpool q (hpool' hq)

end MarginModel
