/- Proofs: end-to-end soundness of the verifier. -/
import MarginModel.Proofs.Tree
import MarginModel.Proofs.Merkle
import Mathlib.Data.List.Perm.Subperm

namespace MarginModel

open StrandsLean Node Bundle

variable {P : Params} {Good GoodEnv : ℕ → Prop} {KP : ℕ → Prop} {Ap : ℕ → Msg → Prop}
  {B : Bundle Strand}

/-- The leaves a verifier accepted are exactly the entries of the final run's interface,
and they fix the meaning of every statement. -/
theorem leaves_exact {inp : Input} (hc : Checks P inp) (hpub : inp.isPublic = true)
    {leaves : List Leaf} (hsize : leaves.length = (out P inp).size)
    (hdist : (leaves.map (·.1.name)).Nodup)
    (hroot : ∀ e ∈ leaves, P.H.climb e.2 (P.H.leaf e.1) = (out P inp).iface) :
    (∀ e ∈ leaves, ∃ d ∈ inp.iface, e.1 = entryOf true d) ∧
    (∀ d ∈ inp.iface, ∃ e ∈ leaves, e.1 = entryOf true d) ∧
    FixesMeaning P inp.env (leaves.map (·.1)) := by
  -- every leaf is an entry of the interface
  have htree : (out P inp).iface = P.H.root (Tree.ofList (inp.iface.map (entryOf true))) := by
    simp [out, ifaceTree, hpub]
  have hsound : ∀ e ∈ leaves, ∃ d ∈ inp.iface, e.1 = entryOf true d := fun e he ↦ by
    have := P.H.climb_sound e.1 e.2 _ ((hroot e he).trans htree)
    simp only [Tree.leaves_ofList, List.mem_map] at this
    obtain ⟨d, hd, h⟩ := this
    exact ⟨d, hd, h.symm⟩
  -- and, since there are `size` of them with distinct names, every entry is a leaf
  have hB : (inp.iface.map (entryOf true)).Nodup :=
    List.Nodup.of_map Entry.name (by simpa [List.map_map, Function.comp_def] using
      hc.iface_distinct)
  have hA : (leaves.map (·.1)).Nodup :=
    List.Nodup.of_map Entry.name (by simpa [List.map_map, Function.comp_def] using hdist)
  have hsub : leaves.map (·.1) ⊆ inp.iface.map (entryOf true) := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    obtain ⟨d, hd, h⟩ := hsound e he
    exact List.mem_map.2 ⟨d, hd, h.symm⟩
  have hperm : (leaves.map (·.1)).Perm (inp.iface.map (entryOf true)) :=
    (hA.subperm hsub).perm_of_length_le (by simp [hsize, out])
  have hcomplete : ∀ d ∈ inp.iface, ∃ e ∈ leaves, e.1 = entryOf true d := fun d hd ↦ by
    obtain ⟨e, he, h⟩ := List.mem_map.1 (hperm.symm.subset (List.mem_map.2 ⟨d, hd, rfl⟩))
    exact ⟨e, he, h⟩
  refine ⟨hsound, hcomplete, ⟨?_, ?_, ?_⟩⟩
  · -- closed: a name is resolved to a leaf if the run declares it, else to the environment
    intro x hx n hn
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    obtain ⟨d, hd, hed⟩ := hsound e he
    rw [hed, entryOf_refs_public] at hn
    by_cases hin : n ∈ inp.names
    · obtain ⟨d', hd', hname⟩ := (hc.closed d hd n hn).1 hin
      obtain ⟨e', he', he'd⟩ := hcomplete d' hd'
      exact .inl ⟨e'.1, List.mem_map.2 ⟨e', he', rfl⟩, by rw [he'd, entryOf_name, hname]⟩
    · exact .inr ((hc.closed d hd n hn).2 hin)
  · intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    obtain ⟨d, hd, hed⟩ := hsound e he
    rw [hed, entryOf_name]
    exact hc.no_shadowing hpub d hd
  · intro x hx hthm
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    obtain ⟨d, hd, hed⟩ := hsound e he
    rw [hed, entryOf_isThm] at hthm
    rw [hed]
    exact entryOf_public_def hthm

/-- **End-to-end soundness.** See `Properties.verifier_sound` for the statement in words. -/
theorem verifier_sound (hB : IsBundle B) (hS : BundleInSS B (Space (guest P Good) KP Ap))
    {V : Policy}
    (hthr : ∀ S : List ℕ, S.Nodup → S ⊆ V.signers → (∀ s ∈ S, KP s) → S.length < V.threshold)
    (hsign : ∀ s L, s ∈ V.signers → Ap s (.lists L) → ListOK Good GoodEnv L)
    {L : TrustLists} {sigs : Msg} {i n0 : ℕ} {J : Journal} {leaves : List Leaf}
    (hv : (⟨(n0, [⊖ sigs, ⊖ .zk i (.jr J)]), 1⟩ : Node Strand) ∈ B)
    (hacc : VAccepts P V L sigs i J leaves) :
    Good i ∧ GoodEnv J.env ∧
    TreeOK P i KP Ap J.owner J.kernels J.uses J ∧
    (∀ c ∈ V.require, ∃ k ∈ c, TreeOK P i KP Ap J.owner [k] J.uses J) ∧
    (¬ KP J.owner → Ap J.owner (.jr J)) ∧
    FixesMeaning P J.env (leaves.map (·.1)) ∧
    ∃ inp : Input, J = out P inp ∧ Checks P inp ∧
      (∀ k ∈ J.kernels,
        P.Accepts k inp.env (inp.opened.map fun o ↦ (o.decl, o.full)) inp.user) ∧
      (∀ e ∈ leaves, ∃ d ∈ inp.iface, e.1 = entryOf true d) ∧
      (∀ d ∈ inp.iface, ∃ e ∈ leaves, e.1 = entryOf true d) := by
  obtain ⟨S, hnd, hlen, hsub, hsigs⟩ := hacc.signed
  -- one of the signers is honest
  obtain ⟨s, hsS, hs⟩ : ∃ s ∈ S, ¬ KP s := by
    by_contra h
    push Not at h
    exact absurd (hthr S hnd hsub h) (by omega)
  have h0 := first_mem hB hv Nat.one_pos
  have hok := hsign s L (hsub hsS) (sig_approved hB hS hs h0 (hsigs s hsS))
  obtain ⟨ks, hck, -⟩ := hacc.image_listed
  have hG : Good i := hok.1 _ hck
  -- the receipt is valid, and its tree is good
  have hval := receipt_valid hB hS i _ hv (.jr J) (sub_refl _)
  have htree := tree_ok_root hG hval hacc.self_ok (fun _ h ↦ h)
  -- the final run
  obtain ⟨inp, hJ, hc, -⟩ : ∃ inp, J = out P inp ∧ Checks P inp ∧ True := by
    cases hval with
    | mk w _ hr _ _ =>
      obtain ⟨J', hJ', inp, rfl, hc, -⟩ := hr.2 hG
      cases hJ'
      exact ⟨inp, rfl, hc, trivial⟩
  subst hJ
  have hpub : inp.isPublic = true := hacc.is_public
  obtain ⟨hsound, hcomplete, hmean⟩ :=
    leaves_exact hc hpub hacc.all_leaves hacc.distinct hacc.on_root
  refine ⟨hG, hok.2 _ hacc.env_listed, htree, fun c hc' ↦ ?_,
    fun ha ↦ final_approved hG hval hacc.is_public ha, hmean, inp, rfl, hc,
    fun k hk ↦ hc.kernels_accept k (mem_out_kernels hk).1, hsound, hcomplete⟩
  obtain ⟨k, hkc, hkJ⟩ := hacc.policy_ok c hc'
  exact ⟨k, hkc, tree_ok_root hG hval hacc.self_ok (by simpa using hkJ)⟩

/-- Public theorem leaves carry no proof. -/
theorem leaves_proof_free {e : Entry} {d : Decl} (he : e = entryOf true d)
    (hthm : d.isThm = true) : e.body = none := by
  rw [he]; exact entryOf_public_thm hthm

end MarginModel
