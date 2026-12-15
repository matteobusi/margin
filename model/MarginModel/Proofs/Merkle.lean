/- Proofs: meanings, interface trees and Merkle openings. -/
import MarginModel.Protocol

namespace MarginModel

@[simp] theorem meaning_name (f : Bool) (d : Decl) : (meaning f d).name = d.name := rfl
@[simp] theorem meaning_stmt (f : Bool) (d : Decl) : (meaning f d).stmt = d.stmt := rfl
@[simp] theorem meaning_isThm (f : Bool) (d : Decl) : (meaning f d).isThm = d.isThm := rfl

/-- Theorems carry no proof in their meaning. -/
theorem meaning_thm {d : Decl} (h : d.isThm = true) (f : Bool) : (meaning f d).body = none := by
  simp [meaning, h]

/-- A definition with its body shows it. -/
theorem meaning_def {d : Decl} (h : d.isThm = false) : (meaning true d).body ≠ none := by
  simp [meaning, h]

@[simp] theorem Tree.leaves_ofList : ∀ l : List Leaf, (Tree.ofList l).leaves = l
  | [] => rfl
  | e :: es => by simp [Tree.ofList, Tree.leaves, Tree.leaves_ofList es]

namespace HashFn

variable (H : HashFn)

/-- **Openings are sound.** If an audit path takes the hash of `l` to the root of `t`,
then `l` is a leaf of `t`. -/
theorem climb_sound (l : Leaf) : ∀ (p : Path) (t : Tree),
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
theorem ifaceTree_leaves (inp : Input) : (ifaceTree inp).leaves =
    if inp.isPublic then inp.iface.map (fun p ↦ .pub (meaning p.2 p.1))
    else .salt inp.salt :: inp.iface.map (fun p ↦ .priv p.1 (inp.envRefs p.1)) := by
  unfold ifaceTree; split <;> simp [Tree.leaves]

/-- A private leaf on the root of a run's interface is a declaration of a private
interface. -/
theorem priv_on_root {P : Params} {inp : Input} {d : Decl} {r : List ℕ} {p : Path}
    (h : P.H.climb p (P.H.leaf (.priv d r)) = (out P inp).iface) :
    inp.isPublic = false ∧ (∃ f, (d, f) ∈ inp.iface) ∧ r = inp.envRefs d := by
  have := P.H.climb_sound _ p _ h
  rw [ifaceTree_leaves] at this
  split at this
  · simp at this
  · rename_i hp
    simp only [List.mem_cons, List.mem_map, reduceCtorEq, false_or] at this
    obtain ⟨q, hq, he⟩ := this
    cases he
    exact ⟨by simpa using hp, ⟨q.2, hq⟩, rfl⟩

/-- A public leaf on the root of a public run's interface is the meaning of an interface
declaration. -/
theorem pub_on_root {P : Params} {inp : Input} {e : Entry} {p : Path}
    (hpub : inp.isPublic = true)
    (h : P.H.climb p (P.H.leaf (.pub e)) = (out P inp).iface) :
    ∃ q ∈ inp.iface, e = meaning q.2 q.1 := by
  have := P.H.climb_sound _ p _ h
  rw [ifaceTree_leaves] at this
  simp only [hpub, ite_true] at this
  simp only [List.mem_map] at this
  obtain ⟨q, hq, he⟩ := this
  exact ⟨q, hq, by cases he; rfl⟩

end MarginModel
