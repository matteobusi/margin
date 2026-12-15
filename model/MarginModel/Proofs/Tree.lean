/- Proofs: the tree theorem. -/
import MarginModel.Proofs.Strands

namespace MarginModel

open StrandsLean Node Bundle

variable {P : Params} {Good : ℕ → Prop} {KP : ℕ → Prop} {Ap : ℕ → Msg → Prop} {i : ℕ}

theorem mem_out_kernels {inp : Input} {k : ℕ} (h : k ∈ (out P i inp).kernels) :
    k ∈ inp.kernels ∧ ∀ d ∈ inp.deps, k ∈ d.kernels := by
  simpa [out, List.mem_filter] using h

theorem usesOf_sub_out {inp : Input} {d : Journal} (hd : d ∈ inp.deps) :
    usesOf inp.owner d ⊆ (out P i inp).uses := fun u hu ↦ by
  simp only [out, List.mem_flatMap]; exact ⟨d, hd, hu⟩

/-- **The tree theorem.** A valid journal of a good image has a tree in which every kernel
it lists accepted every run, and every module of another owner is listed in `uses` and
approved by its owner. -/
theorem tree_ok (hG : Good i) {j : Msg} (hv : Valid (guest P Good) KP Ap i j) :
    ∀ J, j = .jr J → ∀ Ks U, Ks ⊆ J.kernels → J.uses ⊆ U → TreeOK P i KP Ap Ks U J := by
  induction hv with
  | mk w j hr hsig _ ih =>
    intro J hj Ks U hK hU
    obtain ⟨J', hJ', inp, rfl, hd, hk, hax, happ, -⟩ := hr.2 hG
    subst hj
    cases hJ'
    refine .mk inp (fun d h ↦ ⟨(hd d h).1, (hd d h).2.1, (hd d h).2.2.1⟩)
      (fun k h ↦ hk k (mem_out_kernels (hK h)).1) hax (fun d h hne ↦ ⟨?_, ?_⟩) ?_
    · exact hU (usesOf_sub_out h (by simp [usesOf, hne]))
    · exact fun ha ↦ hsig _ _ (happ d h hne) ha
    · intro d h
      exact ih (.jr d) (hd d h).2.2.2 d rfl Ks U
        (fun k hk' ↦ (mem_out_kernels (hK hk')).2 d h)
        (fun u hu ↦ hU (usesOf_sub_out h (by simp [usesOf, hu])))

/-- **Final approval.** The owner of a valid public journal approved it. -/
theorem final_approved (hG : Good i) {J : Journal} (hv : Valid (guest P Good) KP Ap i (.jr J))
    (hpub : J.isPublic = true) (ha : ¬ KP J.owner) : Ap J.owner (.jr J) := by
  cases hv with
  | mk w _ hr hsig _ =>
    obtain ⟨J', hJ', inp, rfl, -, -, -, -, hfin⟩ := hr.2 hG
    cases hJ'
    exact hsig _ _ (hfin hpub) ha

/-- For a receipt in a bundle: the tree theorem, with the kernels and `uses` of the
journal, and the final approval. -/
theorem receipt_tree {B : Bundle Strand} (hB : IsBundle B)
    (hS : BundleInSS B (Space (guest P Good) KP Ap)) (hG : Good i) {J : Journal}
    {n : Node Strand} (hn : n ∈ B) (hj : Msg.zk i (.jr J) ⊏ unsTerm n) :
    TreeOK P i KP Ap J.kernels J.uses J ∧
      (J.isPublic = true → ¬ KP J.owner → Ap J.owner (.jr J)) := by
  have hv := receipt_valid hB hS i n hn _ hj
  exact ⟨tree_ok hG hv J rfl _ _ (fun _ h ↦ h) (fun _ h ↦ h),
    fun hp ha ↦ final_approved hG hv hp ha⟩

end MarginModel
