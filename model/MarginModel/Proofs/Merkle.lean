/- Proofs: meanings, interface trees and Merkle openings. -/
import MarginModel.Protocol

namespace MarginModel

variable {σ : Syntax}

@[simp] theorem meaning_name (d : Decl σ) : (meaning d).name = d.name := rfl
@[simp] theorem meaning_stmt (d : Decl σ) : (meaning d).stmt = d.stmt := rfl
@[simp] theorem meaning_isThm (d : Decl σ) : (meaning d).isThm = d.isThm := rfl

/-- Theorems carry no proof in their meaning. -/
theorem meaning_thm {d : Decl σ} (h : d.isThm = true) : (meaning d).body = none := by
  simp [meaning, h]

@[simp] theorem Tree.leaves_ofList : ∀ l : List (Leaf σ), (Tree.ofList l).leaves = l
  | [] => rfl
  | e :: es => by simp [Tree.ofList, Tree.leaves, Tree.leaves_ofList es]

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

end HashFn

/-- The leaves of an interface tree. -/
theorem ifaceTree_leaves (H : HashFn σ) (inp : Input σ) : (ifaceTree H inp).leaves =
    if inp.isPublic then inp.iface.map (fun d ↦ .pub (meaning d))
    else inp.iface.mapIdx (fun k d ↦ .priv (H.leafSalt inp.salt k) d) := by
  unfold ifaceTree; split <;> simp

/-- A private leaf on the root of a run's interface is a declaration of a private
interface. -/
theorem priv_on_root {P : Params σ} {inp : Input σ} {d : Decl σ} {r : ℕ} {p : Path}
    (h : P.H.climb p (P.H.leaf (.priv r d)) = (out P inp).iface) :
    inp.isPublic = false ∧ d ∈ inp.iface := by
  have := P.H.climb_sound _ p _ h
  rw [ifaceTree_leaves] at this
  split at this
  · simp at this
  · rename_i hp
    obtain ⟨k, hk, he⟩ := List.mem_mapIdx.1 this
    cases he
    exact ⟨by simpa using hp, List.getElem_mem _⟩

/-- A public leaf on the root of a public run's interface is the meaning of an interface
declaration. -/
theorem pub_on_root {P : Params σ} {inp : Input σ} {e : Entry σ} {p : Path}
    (hpub : inp.isPublic = true)
    (h : P.H.climb p (P.H.leaf (.pub e)) = (out P inp).iface) :
    ∃ d ∈ inp.iface, e = meaning d := by
  have := P.H.climb_sound _ p _ h
  rw [ifaceTree_leaves] at this
  simp only [hpub, ite_true] at this
  simp only [List.mem_map] at this
  obtain ⟨q, hq, he⟩ := this
  exact ⟨q, hq, by cases he; rfl⟩

end MarginModel
