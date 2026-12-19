/- Proofs: meanings, interface trees and Merkle openings. -/
module

public import MarginModel.Protocol

@[expose] public section

namespace MarginModel

variable {σ : Syntax}

@[simp] theorem meaning_name (d : Decl σ) : (meaning d).name = d.name := rfl
@[simp] theorem meaning_names (d : Decl σ) : (meaning d).names = d.names := rfl
@[simp] theorem meaning_stmt (d : Decl σ) : (meaning d).stmt = d.stmt := rfl
@[simp] theorem meaning_isThm (d : Decl σ) : (meaning d).isThm = d.isThm := rfl
@[simp] theorem meaning_axioms (d : Decl σ) : (meaning d).axioms = d.axioms := rfl

@[simp] theorem names_nil : names ([] : List (Entry σ)) = [] := rfl
@[simp] theorem names_cons (e : Entry σ) (E : List (Entry σ)) :
    names (e :: E) = e.names ++ names E := rfl
@[simp] theorem names_append (E F : List (Entry σ)) : names (E ++ F) = names E ++ names F := by
  simp [names]
theorem mem_names {E : List (Entry σ)} {n : σ.Name} : n ∈ names E ↔ ∃ x ∈ E, n ∈ x.names := by
  simp [names]

/-- Theorems carry no proof in their meaning. -/
theorem meaning_thm {d : Decl σ} (h : d.isThm = true) : (meaning d).body = none := by
  simp [meaning, h]

theorem Tree.split_go {n : ℕ} : ∀ (f k : ℕ), 1 ≤ k → k < n →
    1 ≤ Tree.split.go n f k ∧ Tree.split.go n f k < n
  | 0, k, h1, h2 => ⟨h1, h2⟩
  | f + 1, k, h1, h2 => by
    simp only [Tree.split.go]
    split
    · exact Tree.split_go f (2 * k) (by omega) (by omega)
    · exact ⟨h1, h2⟩

theorem Tree.split_bounds {n : ℕ} (h : 2 ≤ n) : 1 ≤ Tree.split n ∧ Tree.split n < n :=
  Tree.split_go n 1 le_rfl (by omega)

theorem Tree.leaves_build : ∀ (f : ℕ) (l : List (Leaf σ)), l.length ≤ f + 1 →
    (Tree.build f l).leaves = l
  | f, [], _ => by cases f <;> rfl
  | f, [_], _ => by cases f <;> rfl
  | 0, _ :: _ :: _, h => by simp at h
  | f + 1, a :: b :: r, h => by
    have ⟨h1, h2⟩ := Tree.split_bounds (n := r.length + 2) (by omega)
    simp only [List.length_cons] at h
    simp only [Tree.build, Tree.leaves]
    rw [Tree.leaves_build f _ (by simp; omega), Tree.leaves_build f _ (by simp; omega),
      List.take_append_drop]

@[simp] theorem Tree.leaves_ofList (l : List (Leaf σ)) : (Tree.ofList l).leaves = l :=
  Tree.leaves_build _ l (by omega)

namespace HashFn

variable (H : HashFn σ)

/-- **Openings are sound.** If an audit path takes the hash of `l` to the root of `t`,
then `l` is a leaf of `t`. -/
theorem climb_sound (l : Leaf σ) : ∀ (p : Path) (t : Tree σ),
    H.climb p (H.leaf l) = H.root t → l ∈ t.leaves
  | [], t, h => by
    cases t with
    | empty => exact absurd h.symm (H.empty_ne_leaf l)
    | leaf l' => simp [climb, root] at h; simp [Tree.leaves, H.leaf_inj h]
    | node a b => exact absurd h (H.leaf_ne_node _ _ _)
  | (b, s) :: p, t, h => by
    cases t with
    | empty => cases b <;> exact absurd h.symm (H.empty_ne_node _ _)
    | leaf l' => cases b <;> exact absurd h.symm (H.leaf_ne_node _ _ _)
    | node l' r =>
      simp only [Tree.leaves, List.mem_append]
      cases b
      · exact .inl (climb_sound l p l' (H.node_inj h).1)
      · exact .inr (climb_sound l p r (H.node_inj h).2)

/-- **Roots are injective** on trees. -/
theorem root_inj : ∀ t t' : Tree σ, H.root t = H.root t' → t = t'
  | .empty, .empty, _ => rfl
  | .empty, .leaf _, h => absurd h (H.empty_ne_leaf _)
  | .empty, .node _ _, h => absurd h (H.empty_ne_node _ _)
  | .leaf _, .empty, h => absurd h.symm (H.empty_ne_leaf _)
  | .leaf _, .leaf _, h => by rw [H.leaf_inj h]
  | .leaf _, .node _ _, h => absurd h (H.leaf_ne_node _ _ _)
  | .node _ _, .empty, h => absurd h.symm (H.empty_ne_node _ _)
  | .node _ _, .leaf _, h => absurd h.symm (H.leaf_ne_node _ _ _)
  | .node a b, .node c d, h => by
    obtain ⟨h1, h2⟩ := H.node_inj h
    rw [root_inj a c h1, root_inj b d h2]

/-- **Roots are injective:** two lists of leaves with the same root are equal. -/
theorem root_ofList_inj (a b : List (Leaf σ))
    (h : H.root (Tree.ofList a) = H.root (Tree.ofList b)) : a = b := by
  simpa using congrArg Tree.leaves (root_inj H _ _ h)

end HashFn

/-- The leaves of an interface tree. -/
theorem ifaceTree_leaves (H : HashFn σ) (inp : Input σ) : (ifaceTree H inp).leaves =
    if inp.isPublic then inp.iface.map .pub
    else inp.iface.mapIdx (fun k e ↦ .priv (H.leafSalt inp.salt k) e) := by
  unfold ifaceTree; split <;> simp

/-- A private leaf on the root of a run's interface is an entry of a private interface. -/
theorem priv_on_root {P : Params σ} {inp : Input σ} {e : Entry σ} {r : Hash} {p : Path}
    (h : P.H.climb p (P.H.leaf (.priv r e)) = (out P inp).iface) :
    inp.isPublic = false ∧ e ∈ inp.iface := by
  have := P.H.climb_sound _ p _ h
  rw [ifaceTree_leaves] at this
  split at this
  · simp at this
  · rename_i hp
    obtain ⟨k, hk, he⟩ := List.mem_mapIdx.1 this
    cases he
    exact ⟨by simpa using hp, List.getElem_mem _⟩

/-- The leaves whose root is that of a public run's interface are its interface. -/
theorem shown_exact {P : Params σ} {inp : Input σ} (hpub : inp.isPublic = true)
    {shown : List (Entry σ)} (h : P.H.root (Tree.ofList (shown.map .pub)) = (out P inp).iface) :
    shown = inp.iface := by
  have h' : (out P inp).iface = P.H.root (Tree.ofList (inp.iface.map .pub)) := by
    simp [out, ifaceTree, hpub]
  have := P.H.root_ofList_inj _ _ (h.trans h')
  exact List.map_injective_iff.2 (fun _ _ h ↦ Leaf.pub.inj h) this

end MarginModel
