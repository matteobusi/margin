/- Proofs: the tree theorem. -/
module

public import MarginModel.Abstract.Proofs
public import MarginModel.Spec.Proofs.Scope
public import Mathlib.Data.List.Dedup

@[expose] public section

namespace MarginModel

variable {σ : Syntax}

open StrandsLean Node Bundle

variable {P : Params σ} {Good : Image → Prop} {KP : Principal → Prop} {Ap : Principal → Msg → Prop} {i : Image}
  {run : Check → Prop}

theorem mem_out_kernels {inp : Input P} {k : Kernel} (h : k ∈ (out P inp).kernels) :
    k ∈ inp.kernels ∧ ∀ d ∈ inp.deps, k ∈ d.kernels := by
  simpa [out, List.mem_filter] using h

theorem mem_usesOf {owner : Principal} {d : Journal} {u : Hash × Module × Principal} :
    u ∈ usesOf owner d ↔ (u = (d.iface, d.module, d.owner) ∨ u ∈ d.uses) ∧ u.2.2 ≠ owner := by
  simp [usesOf, List.mem_filter]

theorem mem_out_uses {inp : Input P} {u : Hash × Module × Principal} :
    u ∈ (out P inp).uses ↔ ∃ d ∈ inp.deps, u ∈ usesOf inp.owner d := by
  simp [out, List.mem_dedup, List.mem_flatMap]

/-- **Every other owner in the tree is in `uses`** (P4): `out` keeps, for
each dependency, its own triple and its `uses`, less the run's owner. -/
theorem owners_listed {inp r : Input P} (ht : InTree P inp r) (hne : r.owner ≠ inp.owner) :
    ∃ u ∈ (out P inp).uses, u.2.2 = r.owner := by
  induction ht with
  | self => exact absurd rfl hne
  | @dep inp r r' hmem _ ih =>
    by_cases ho : r.owner = r'.owner
    · exact ⟨_, mem_out_uses.mpr ⟨_, hmem, mem_usesOf.mpr ⟨.inl rfl, fun h ↦ hne (ho.trans h)⟩⟩,
        by simp [out, ho]⟩
    · obtain ⟨u, hu, hou⟩ := ih ho
      exact ⟨u, mem_out_uses.mpr ⟨_, hmem, mem_usesOf.mpr ⟨.inr hu, fun h ↦ hne (hou.symm.trans h)⟩⟩, hou⟩

/-- **The guest keeps its invariant** (`Preserves`). A run
of a good image whose witness has approved signatures, and receipts of the same image
that keep `GoodTree`, commits a journal that keeps `GoodTree`: its checks make the run
good, given that the runs below are. -/
theorem guest_preserves (hrun : ∀ c : Check, c.Needed → run c) :
    Preserves (guestWith P Good run) Good KP Ap (GoodTree P run KP Ap) := by
  intro i w inp j hG hr hsig ih J hj hself
  obtain ⟨rfl, hc⟩ := hr.2 hG
  cases hj
  have chk : ∀ c : Check, c.Needed → c.holds P w inp := fun c h ↦ hc c (hrun c h)
  refine ⟨fun hpub ha ↦ hsig _ _ (chk .finalApproval (by decide) hpub) ha, fun hge Ks hK ↦ ?_⟩
  have hi : inp.self = i := hself
  -- each dependency: a good run, as its receipt keeps the invariant
  have hdep : ∀ d ∈ inp.deps, ∃ dinp dw, d = out P dinp ∧
      (∀ c, run c → c.holds P dw dinp) ∧ RunOK P i KP Ap (out P inp).env Ks dinp ∧
      UsesApproved KP Ap d := by
    intro d hd
    have hrec : Msg.zk i (.jr d) ⊏ w := hi ▸ chk .depReceipts (by decide) d hd
    have hds : d.self = i := (chk .depsSameImage (by decide) d hd).trans hi
    have hde : d.env = (out P inp).env := chk .depsSameEnv (by decide) d hd
    obtain ⟨dinp, dw, h1, h2, h3, h4⟩ :=
      (ih (.jr d) hrec d rfl hds).2 (hde ▸ hge) Ks (fun k hk ↦ (mem_out_kernels (hK hk)).2 d hd)
    exact ⟨dinp, dw, h1, h2, hde ▸ h3, h4⟩
  classical
  let below : Journal → Input P := fun d ↦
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
  · refine .mk inp below hi rfl (fun d hd ↦ (chk .envOpened (by decide) d hd).2 hge)
      (fun k hk ↦ chk .kernelsAccept (by decide) k (mem_out_kernels (hK hk)).1)
      (fun d hd ↦ ⟨(chk .axiomsOK (by decide) d hd).1, (chk .axiomsOK (by decide) d hd).2.1⟩)
      (fun d hd hne ha ↦ hsig _ _ (chk .depApprovals (by decide) d hd hne) ha)
      (fun d hd ↦ (hbelow d hd).choose_spec.1)
      (context_scoped (chk .envClosed (by decide))
        (fun o ho ↦ (chk .openedOnRoot (by decide) o ho).1) (chk .openedClosed (by decide))
        (chk .namesUnique (by decide)))
      (chk .openedClosed (by decide)) (chk .fresh (by decide) hge) (chk .notReserved (by decide))
      (fun x hx ↦ (chk .ifaceCone (by decide) x hx).mem)
      (fun d hd ↦ (hbelow d hd).choose_spec.2.2.1) ?_
      (fun d hd ↦ (chk .envOpened (by decide) d hd).1)
      (fun d hd ↦ (chk .userKinds (by decide) d hd).2) (chk .namesUnique (by decide))
      (fun d hd ↦ (chk .userKinds (by decide) d hd).1)
    intro o ho
    obtain ⟨hne, hsrc⟩ := chk .openedOnRoot (by decide) o ho
    refine ⟨hne, fun s hs ↦ ?_⟩
    obtain ⟨hod, hroot⟩ := hsrc s hs
    obtain ⟨dw, heq, -, -⟩ := hbelow s.dep hod
    rw [heq] at hroot
    exact ⟨hod, (priv_on_root hroot).2⟩
  · intro u hu ha
    obtain ⟨d, hd, hu'⟩ := mem_out_uses.1 hu
    obtain ⟨hu'', hne⟩ := mem_usesOf.1 hu'
    rcases hu'' with rfl | hu''
    · exact ⟨d, rfl, hsig _ _ (chk .depApprovals (by decide) d hd hne) ha⟩
    · exact (hbelow d hd).choose_spec.2.2.2 u hu'' ha

/-- The interface of a good run is made of its declarations. -/
theorem RunOK.iface_pool {e : Hash} {Ks : List Kernel} {inp : Input P}
    (h : RunOK P i KP Ap e Ks inp) : inp.iface ⊆ inp.pool := by
  cases h with
  | mk _ _ _ _ _ _ _ _ _ _ _ _ _ hiface _ _ _ _ _ _ => exact hiface

/-- In a good tree, no name a declaration of a run defines is an environment name: each
run proved its own names absent, and openings come from runs below. -/
theorem RunOK.pool_fresh {e : Hash} {Ks : List Kernel} {inp : Input P}
    (h : RunOK P i KP Ap e Ks inp) : ∀ x ∈ inp.pool, ∀ n ∈ x.names, P.envDecl e n = none := by
  induction h with
  | mk inp below _ _ _ _ _ _ _ _ _ hfresh _ _ hrun hopen _ _ _ _ ih =>
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hx
      obtain ⟨hne, hsrc⟩ := hopen o ho
      obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil _ hne
      obtain ⟨hsd, hif⟩ := hsrc s hs
      exact ih s.dep hsd _ ((hrun s.dep hsd).iface_pool hif)
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hx
      exact hfresh d hd

/-- In a good tree, every declaration of a run was declared by some run of its tree: an
opening comes from the interface of a run below, which is made of its declarations. -/
theorem RunOK.pool_declared {e : Hash} {Ks : List Kernel} {inp : Input P}
    (h : RunOK P i KP Ap e Ks inp) :
    ∀ x ∈ inp.pool, ∃ r, InTree P inp r ∧ x ∈ r.user.map meaning := by
  induction h with
  | mk inp below _ _ _ _ _ _ hdeps _ _ _ _ _ hrun hopen _ _ _ _ ih =>
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hx
      obtain ⟨hne, hsrc⟩ := hopen o ho
      obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil _ hne
      obtain ⟨hsd, hif⟩ := hsrc s hs
      obtain ⟨r, hr, hx'⟩ := ih s.dep hsd _ ((hrun s.dep hsd).iface_pool hif)
      exact ⟨r, .dep _ (hdeps s.dep hsd ▸ hsd) hr, hx'⟩
    · exact ⟨inp, .self _, hx⟩

/-- In a good tree, every declaration of a run has allowed axioms. -/
theorem RunOK.pool_axioms {e : Hash} {Ks : List Kernel} {inp : Input P}
    (h : RunOK P i KP Ap e Ks inp) : ∀ x ∈ inp.pool, x.axioms ⊆ P.Ax := by
  induction h with
  | mk inp below _ _ _ _ hax _ _ _ _ _ _ _ hrun hopen _ _ _ _ ih =>
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hx
      obtain ⟨hne, hsrc⟩ := hopen o ho
      obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil _ hne
      obtain ⟨hsd, hif⟩ := hsrc s hs
      exact ih s.dep hsd _ ((hrun s.dep hsd).iface_pool hif)
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hx
      exact (hax d hd).2

/-- In a good tree, no declaration of a run defines a built-in name. -/
theorem RunOK.pool_notReserved {e : Hash} {Ks : List Kernel} {inp : Input P}
    (h : RunOK P i KP Ap e Ks inp) : ∀ x ∈ inp.pool, ∀ n ∈ x.names, n ∉ P.builtinNames := by
  induction h with
  | mk inp below _ _ _ _ _ _ _ _ _ _ hnr _ hrun hopen _ _ _ _ ih =>
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hx
      obtain ⟨hne, hsrc⟩ := hopen o ho
      obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil _ hne
      obtain ⟨hsd, hif⟩ := hsrc s hs
      exact ih s.dep hsd _ ((hrun s.dep hsd).iface_pool hif)
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hx
      exact hnr d hd

/-! ## What a verifier receives from a good image -/

/-- A valid message of a good image keeps an invariant that good images keep. -/
theorem valid_inv {I : Type} {G : Guest I} {Inv : Image → Msg → Prop} {j : Msg}
    (hP : Preserves G Good KP Ap Inv) (hG : Good i) (hv : Valid G Good KP Ap i j) : Inv i j := by
  induction hv with
  | mk i w x j hr hsig _ ih => exact hP i w x j hG hr hsig fun d hd ↦ ih i d hd hG
  | forged _ _ hg => exact absurd hG hg

/-- **A journal that a verifier receives from a good image keeps the invariant** that good
images keep: the receipt is valid (layer 1's `receipt_valid`), so, by induction, every
run under it kept the invariant. -/
theorem received_inv {I : Type} {G : Guest I} {Inv : Image → Msg → Prop} {B : Bundle Strand} {sigs : Msg}
    {J : Journal} (hE : Execution G Good KP Ap B) (hP : Preserves G Good KP Ap Inv) (hG : Good i)
    (h : Received B sigs i J) : Inv i (.jr J) :=
  let ⟨_, hn⟩ := h
  valid_inv hP hG (receipt_valid hE.1 hE.2 i _ hn (.jr J) (sub_refl _))

end MarginModel
