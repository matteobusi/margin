/- Proofs: the tree theorem. -/
import MarginModel.Proofs.Strands
import Mathlib.Data.List.Dedup

namespace MarginModel

open StrandsLean Node Bundle

variable {P : Params} {Good : ℕ → Prop} {KP : ℕ → Prop} {Ap : ℕ → Msg → Prop} {i : ℕ}

theorem mem_out_kernels {inp : Input} {k : ℕ} (h : k ∈ (out P inp).kernels) :
    k ∈ inp.kernels ∧ ∀ d ∈ inp.deps, k ∈ d.kernels := by
  simpa [out, List.mem_filter] using h

theorem mem_usesOf {owner : ℕ} {d : Journal} {u : ℕ × ℕ × ℕ} :
    u ∈ usesOf owner d ↔ (u = (d.iface, d.module, d.owner) ∨ u ∈ d.uses) ∧ u.2.2 ≠ owner := by
  simp [usesOf, List.mem_filter]

theorem mem_out_uses {inp : Input} {u : ℕ × ℕ × ℕ} :
    u ∈ (out P inp).uses ↔ ∃ d ∈ inp.deps, u ∈ usesOf inp.owner d := by
  simp [out, List.mem_dedup, List.mem_flatMap]

/-- **The tree theorem.** A valid journal of a good image whose `self` is the image has a
good tree, for any kernels `Ks` it lists and any `U` that accounts for its owner and its
uses. -/
theorem tree_ok (hG : Good i) {j : Msg} (hv : Valid (guest P Good) KP Ap i j) :
    ∀ J, j = .jr J → J.self = i → ∀ o Ks U, Ks ⊆ J.kernels → Listed o U J.owner →
      (∀ u ∈ J.uses, Listed o U u.2.2) → TreeOK P i KP Ap o Ks U J := by
  induction hv with
  | mk w j hr hsig _ ih =>
    intro J hj hself o Ks U hK hown huses
    obtain ⟨J', hJ', inp, rfl, hc, hw⟩ := hr.2 hG
    subst hj
    cases hJ'
    have hi : inp.self = i := hself
    refine .mk inp hi hc (fun k h ↦ hc.kernels_accept k (mem_out_kernels (hK h)).1)
      (fun d hd hne ↦ ⟨huses _ (mem_out_uses.2 ⟨d, hd, mem_usesOf.2 ⟨.inl rfl, hne⟩⟩),
        fun ha ↦ hsig _ _ (hw.dep_approvals d hd hne) ha⟩) (fun d hd ↦ ?_)
    have hrec := hw.dep_receipts d hd
    rw [hi] at hrec
    refine ih (.jr d) hrec d rfl (((hc.deps_ok d hd).1).trans hi) o Ks U
      (fun k hk ↦ (mem_out_kernels (hK hk)).2 d hd) ?_ ?_
    · by_cases h : d.owner = inp.owner
      · rw [h]; exact hown
      · exact huses _ (mem_out_uses.2 ⟨d, hd, mem_usesOf.2 ⟨.inl rfl, h⟩⟩)
    · intro u hu
      by_cases h : u.2.2 = inp.owner
      · rw [h]; exact hown
      · exact huses _ (mem_out_uses.2 ⟨d, hd, mem_usesOf.2 ⟨.inr hu, h⟩⟩)

/-- **Final approval.** The owner of a valid public journal approved it. -/
theorem final_approved (hG : Good i) {J : Journal} (hv : Valid (guest P Good) KP Ap i (.jr J))
    (hpub : J.isPublic = true) (ha : ¬ KP J.owner) : Ap J.owner (.jr J) := by
  cases hv with
  | mk w _ hr hsig _ =>
    obtain ⟨J', hJ', inp, rfl, -, hw⟩ := hr.2 hG
    cases hJ'
    exact hsig _ _ (hw.final_approval hpub) ha

/-- The tree theorem for the root: owner, kernels and uses of the journal itself. -/
theorem tree_ok_root (hG : Good i) {J : Journal} (hv : Valid (guest P Good) KP Ap i (.jr J))
    (hself : J.self = i) {Ks : List ℕ} (hK : Ks ⊆ J.kernels) :
    TreeOK P i KP Ap J.owner Ks J.uses J :=
  tree_ok hG hv J rfl hself _ _ _ hK (.inl rfl) fun u hu ↦ .inr ⟨u, hu, rfl⟩

/-- For a receipt in a bundle: the tree theorem and the final approval. -/
theorem receipt_tree {B : Bundle Strand} (hB : IsBundle B)
    (hS : BundleInSS B (Space (guest P Good) KP Ap)) (hG : Good i) {J : Journal}
    (hself : J.self = i) {n : Node Strand} (hn : n ∈ B) (hj : Msg.zk i (.jr J) ⊏ unsTerm n) :
    TreeOK P i KP Ap J.owner J.kernels J.uses J ∧
      (J.isPublic = true → ¬ KP J.owner → Ap J.owner (.jr J)) := by
  have hv := receipt_valid hB hS i n hn _ hj
  exact ⟨tree_ok_root hG hv hself (fun _ h ↦ h), fun hp ha ↦ final_approved hG hv hp ha⟩

end MarginModel
