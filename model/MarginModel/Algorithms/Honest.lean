/-
# Algorithms: honest roles agree

Completeness where two roles must agree on bytes they compute separately:

* **owner and citer**: the owner of a module run opens leaf `k` of its interface: the
  leaf's salt and the audit path, computed from its own run (`openLeaf`). The citer's
  `openedOnRoot` accepts it (`openLeaf_ok`);
* **guest and verifier**: a public journal that `run` commits passes every check of
  `verify` about the receipt: it is public, it is the image's, and its leaves are as
  many as it says, in strictly increasing name-hash order, with its root (`receipt_checks`).
  The other checks are about the lists and the configuration.
-/
module

public import MarginModel.Algorithms.Guest

@[expose] public section

namespace MarginModel.Algorithms

open MarginModel

variable {σ : Syntax}

/-! ## Owner and citer -/

/-- The audit path of leaf `k` of tree `t`, from the root down. -/
def pathTo (H : HashFn σ) : Tree σ → ℕ → Option Path
  | .empty, _ => none
  | .leaf _, k => if k = 0 then some [] else none
  | .node l r, k =>
    if k < l.leaves.length then (pathTo H l k).map ((false, H.root r) :: ·)
    else (pathTo H r (k - l.leaves.length)).map ((true, H.root l) :: ·)

theorem pathTo_climb (H : HashFn σ) :
    ∀ (t : Tree σ) (k : ℕ) (l : Leaf σ), t.leaves[k]? = some l →
      ∃ p, pathTo H t k = some p ∧ H.climb p (H.leaf l) = H.root t
  | .empty, _, _, h => by simp [Tree.leaves] at h
  | .leaf l', k, l, h => by
    cases k with
    | zero => simp [Tree.leaves] at h; subst h; exact ⟨[], rfl, rfl⟩
    | succ k => simp [Tree.leaves] at h
  | .node a b, k, l, h => by
    simp only [Tree.leaves] at h
    by_cases hk : k < a.leaves.length
    · rw [List.getElem?_append_left hk] at h
      obtain ⟨p, hp, hc⟩ := pathTo_climb H a k l h
      exact ⟨(false, H.root b) :: p, by simp [pathTo, hk, hp], by simp [HashFn.climb, hc, HashFn.root]⟩
    · rw [List.getElem?_append_right (by omega)] at h
      obtain ⟨p, hp, hc⟩ := pathTo_climb H b _ l h
      exact ⟨(true, H.root a) :: p, by simp [pathTo, hk, hp], by simp [HashFn.climb, hc, HashFn.root]⟩

/-- **The owner's opening** of leaf `k` of its run `inp`: the journal, the leaf's salt,
and the audit path in the interface tree. -/
def openLeaf (P : Params σ) (inp : Input σ) (k : ℕ) : Option Source :=
  (pathTo P.H (ifaceTree P.H inp) k).map fun p ↦ ⟨out P inp, P.H.leafSalt inp.salt k, p⟩

/-- **Honest openings pass**: in a module run, the opening of leaf `k`, whose entry is `e`,
climbs to the journal's interface root, as the citer's `openedOnRoot` requires. -/
theorem openLeaf_ok (P : Params σ) (inp : Input σ) (hpriv : inp.isPublic = false) (k : ℕ)
    (e : Entry σ) (he : inp.iface[k]? = some e) :
    ∃ s, openLeaf P inp k = some s ∧ s.dep = out P inp ∧
      P.H.climb s.path (P.H.leaf (.priv s.salt e)) = s.dep.iface := by
  have hl : (ifaceTree P.H inp).leaves[k]? = some (.priv (P.H.leafSalt inp.salt k) e) := by
    simp [ifaceTree, hpriv, HashFn.tree_leaves, List.getElem?_mapIdx, he]
  obtain ⟨p, hp, hc⟩ := pathTo_climb P.H _ k _ hl
  exact ⟨⟨out P inp, P.H.leafSalt inp.salt k, p⟩, by simp [openLeaf, hp], rfl, hc⟩

/-! ## Guest and verifier -/

theorem cone_sublist (E : List (Entry σ)) (roots : List σ.Name) : (cone E roots).Sublist E := by
  unfold cone
  cases h : E.length with
  | zero => exact List.nil_sublist _
  | succ n => rw [Function.iterate_succ_apply']; exact List.filter_sublist

theorem map_sublist_flatMap {α β} (f : α → β) (g : α → List β) :
    ∀ l : List α, (l.map f).Sublist (l.flatMap fun x ↦ f x :: g x)
  | [] => List.nil_sublist _
  | a :: l => by
    simp only [List.map_cons, List.flatMap_cons, List.cons_append]
    exact (map_sublist_flatMap f g l).trans (List.sublist_append_right _ _) |>.cons_cons _

/-- The computed interface has distinct names, if the run's names are. -/
theorem iface_names_nodup {inp : Input σ} (h : (names inp.pool).Nodup) :
    (inp.withCone.iface.map (·.name)).Nodup := by
  have h1 : (inp.pool.map (·.name)).Nodup :=
    List.Nodup.sublist (map_sublist_flatMap (fun x : Entry σ ↦ x.name) (fun x ↦ x.aux) _) (by simpa [names, Entry.names] using h)
  exact ((h1.sublist ((cone_sublist _ _).map _)).perm
    ((List.mergeSort_perm _ _).map _).symm)

/-- The computed interface is in strictly increasing name-hash order, if the run's names
are distinct and no two names hash alike (A2). -/
theorem iface_sorted (hH : Function.Injective σ.nameHash) {inp : Input σ}
    (h : (names inp.pool).Nodup) :
    inp.withCone.iface.Pairwise (σ.nameHash ·.name < σ.nameHash ·.name) := by
  have hs : inp.withCone.iface.Pairwise
      fun a b ↦ decide (σ.nameHash a.name ≤ σ.nameHash b.name) = true :=
    List.pairwise_mergeSort (fun _ _ _ h1 h2 ↦ by simp_all; exact le_trans h1 h2)
      (fun a b ↦ by simpa using le_total _ _) _
  have hn := List.pairwise_map.1 (iface_names_nodup h)
  exact (hs.and hn).imp fun ⟨h1, h2⟩ ↦ lt_of_le_of_ne (by simpa using h1) (hH.ne h2)

/-- **The verifier accepts what the guest commits, as far as the receipt goes.** A public
journal that `run` commits, shown with its computed interface, passes `isPublic`,
`selfId` and `allLeaves` for its image. -/
theorem receipt_checks (hH : Function.Injective σ.nameHash) {P : Params σ} {K : Kernels P}
    {w : Msg} {inp : Input σ} {J : Journal}
    (hrun : run P K w inp = .ok J) (hpub : inp.isPublic = true) (V : Policy) (now : ℕ)
    (L : TrustLists) (sigs : List Msg) :
    ∀ c ∈ [VCheck.isPublic, .selfId, .allLeaves],
      vcheck P V now L sigs inp.self J inp.withCone.iface c = true := by
  obtain ⟨rfl, hc⟩ := run_sound hrun
  have hnu : (names inp.withCone.pool).Nodup :=
    (List.nodup_append.1 (hc .namesUnique)).2.1
  have hsort := iface_sorted hH (inp := inp) hnu
  intro c hc'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
  rcases hc' with rfl | rfl | rfl
  · simpa [vcheck, out, Input.withCone] using hpub
  · simp [vcheck, out, Input.withCone]
  · simp only [vcheck, decide_eq_true_eq]
    refine ⟨rfl, hsort, ?_⟩
    simp [out, ifaceTree, Input.withCone, hpub]

end MarginModel.Algorithms
