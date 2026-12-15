/- Proofs: the tree theorem. -/
import MarginModel.Proofs.Strands
import MarginModel.Proofs.Merkle
import Mathlib.Data.List.Dedup

namespace MarginModel

open StrandsLean Node Bundle

variable {P : Params} {Good : ℕ → Prop} {KP : ℕ → Prop} {Ap : ℕ → Msg → Prop} {i : ℕ}
  {run : Check → Prop}

theorem mem_out_kernels {inp : Input} {k : ℕ} (h : k ∈ (out P inp).kernels) :
    k ∈ inp.kernels ∧ ∀ d ∈ inp.deps, k ∈ d.kernels := by
  simpa [out, List.mem_filter] using h

theorem mem_usesOf {owner : ℕ} {d : Journal} {u : ℕ × ℕ × ℕ} :
    u ∈ usesOf owner d ↔ (u = (d.iface, d.module, d.owner) ∨ u ∈ d.uses) ∧ u.2.2 ≠ owner := by
  simp [usesOf, List.mem_filter]

theorem mem_out_uses {inp : Input} {u : ℕ × ℕ × ℕ} :
    u ∈ (out P inp).uses ↔ ∃ d ∈ inp.deps, u ∈ usesOf inp.owner d := by
  simp [out, List.mem_dedup, List.mem_flatMap]

/-- **The tree theorem.** A valid journal `J` of a good image `i` with `J.self = i` was
committed by a run with input `inp` (on witness `w`, passing its checks) such that the
runs below it are good for any kernels `Ks` that `J` lists, and every module of another
owner in `uses` was approved. -/
theorem tree_ok (hG : Good i) (hrun : ∀ c : Check, c.Needed → run c) {j : Msg}
    (hv : Valid (guestWith P Good run) KP Ap i j) :
    ∀ J, j = .jr J → J.self = i → ∀ Ks, Ks ⊆ J.kernels →
      ∃ inp w, J = out P inp ∧ (∀ c, run c → c.holds P w inp) ∧
        RunOK P i KP Ap J.env Ks inp ∧ UsesApproved KP Ap J := by
  induction hv with
  | mk w j hr hsig _ ih =>
    intro J hj hself Ks hK
    obtain ⟨J', hJ', inp, rfl, hc⟩ := hr.2 hG
    subst hj
    cases hJ'
    have chk : ∀ c : Check, c.Needed → c.holds P w inp := fun c h ↦ hc c (hrun c h)
    have hi : inp.self = i := hself
    -- each dependency: a good run, by induction
    have hdep : ∀ d ∈ inp.deps, ∃ dinp dw, d = out P dinp ∧
        (∀ c, run c → c.holds P dw dinp) ∧ RunOK P i KP Ap (out P inp).env Ks dinp ∧
        UsesApproved KP Ap d := by
      intro d hd
      have hrec : Msg.zk i (.jr d) ⊏ w := hi ▸ chk .depReceipts (by decide) d hd
      have hds : d.self = i := (chk .depsSameImage (by decide) d hd).trans hi
      have hde : d.env = (out P inp).env := chk .depsSameEnv (by decide) d hd
      obtain ⟨dinp, dw, h1, h2, h3, h4⟩ :=
        ih (.jr d) hrec d rfl hds Ks (fun k hk ↦ (mem_out_kernels (hK hk)).2 d hd)
      exact ⟨dinp, dw, h1, h2, hde ▸ h3, h4⟩
    classical
    let below : Journal → Input := fun d ↦
      if h : ∃ dinp dw, d = out P dinp ∧ (∀ c, run c → c.holds P dw dinp) ∧
          RunOK P i KP Ap (out P inp).env Ks dinp ∧ UsesApproved KP Ap d
      then h.choose else inp
    have hbelow : ∀ d ∈ inp.deps, ∃ dw, d = out P (below d) ∧
        (∀ c, run c → c.holds P dw (below d)) ∧
        RunOK P i KP Ap (out P inp).env Ks (below d) ∧ UsesApproved KP Ap d := by
      intro d hd
      have h := hdep d hd
      simp only [below, h, ↓reduceDIte]
      exact h.choose_spec
    refine ⟨inp, w, rfl, hc, ?_, ?_⟩
    · refine .mk inp below hi rfl (chk .envOpened (by decide))
        (fun k hk ↦ chk .kernelsAccept (by decide) k (mem_out_kernels (hK hk)).1)
        (chk .axiomsOK (by decide))
        (fun d hd hne ha ↦ hsig _ _ (chk .depApprovals (by decide) d hd hne) ha)
        (fun d hd ↦ (hbelow d hd).choose_spec.1)
        (chk .openedClosed (by decide)) (chk .openedDefsFull (by decide))
        (chk .ifaceInPool (by decide))
        (fun d hd ↦ (hbelow d hd).choose_spec.2.2.1) ?_
      intro o ho
      obtain ⟨hod, hroot⟩ := chk .openedOnRoot (by decide) o ho
      obtain ⟨dw, heq, -, -⟩ := hbelow o.dep hod
      rw [heq] at hroot
      obtain ⟨-, hf, hr⟩ := priv_on_root hroot
      exact ⟨hod, hf, hr⟩
    · intro u hu ha
      obtain ⟨d, hd, hu'⟩ := mem_out_uses.1 hu
      obtain ⟨hu'', hne⟩ := mem_usesOf.1 hu'
      rcases hu'' with rfl | hu''
      · exact ⟨d, rfl, hsig _ _ (chk .depApprovals (by decide) d hd hne) ha⟩
      · exact (hbelow d hd).choose_spec.2.2.2 u hu'' ha

/-- **Final approval.** The owner of a valid public journal approved it. -/
theorem final_approved (hG : Good i) (hrun : ∀ c : Check, c.Needed → run c) {J : Journal}
    (hv : Valid (guestWith P Good run) KP Ap i (.jr J)) (hpub : J.isPublic = true)
    (ha : ¬ KP J.owner) : Ap J.owner (.jr J) := by
  cases hv with
  | mk w _ hr hsig _ =>
    obtain ⟨J', hJ', inp, rfl, hc⟩ := hr.2 hG
    cases hJ'
    exact hsig _ _ (hc .finalApproval (hrun _ (by decide)) hpub) ha

end MarginModel
