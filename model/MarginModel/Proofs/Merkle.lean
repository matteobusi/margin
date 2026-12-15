/- Proofs: interface entries and Merkle openings. -/
import MarginModel.Protocol

namespace MarginModel

/-- Public theorem entries carry no proof. -/
theorem entryOf_public_thm {d : Decl} (h : d.isThm = true) : (entryOf true d).body = none := by
  simp [entryOf, h]

/-- Public definition entries carry their body. -/
theorem entryOf_public_def {d : Decl} (h : d.isThm = false) : (entryOf true d).body ≠ none := by
  simp [entryOf, h]

@[simp] theorem entryOf_name (pub : Bool) (d : Decl) : (entryOf pub d).name = d.name := rfl
@[simp] theorem entryOf_isThm (pub : Bool) (d : Decl) : (entryOf pub d).isThm = d.isThm := rfl
@[simp] theorem entryOf_refs_public (d : Decl) : (entryOf true d).refs = coneRefs d := rfl

@[simp] theorem Tree.leaves_ofList : ∀ l : List Entry, (Tree.ofList l).leaves = l
  | [] => rfl
  | e :: es => by simp [Tree.ofList, Tree.leaves, Tree.leaves_ofList es]

namespace HashFn

variable (H : HashFn)

/-- **Openings are sound.** If an audit path takes the hash of `e` to the root of `t`,
then `e` is an entry of `t`. -/
theorem climb_sound (e : Entry) : ∀ (p : Path) (t : Tree),
    H.climb p (H.leaf e) = H.root t → e ∈ t.leaves
  | [], t, h => by
    cases t with
    | empty => exact absurd h.symm (H.empty_ne_leaf e)
    | leaf e' => simp [climb, root] at h; simp [Tree.leaves, H.leaf_inj h]
    | salt s => exact absurd h.symm (H.salt_ne_leaf _ _)
    | node l r => exact absurd h (H.leaf_ne_node _ _ _)
  | (b, s) :: p, t, h => by
    cases t with
    | empty => cases b <;> exact absurd h.symm (H.empty_ne_node _ _)
    | leaf e' => cases b <;> exact absurd h.symm (H.leaf_ne_node _ _ _)
    | salt s' => cases b <;> exact absurd h.symm (H.salt_ne_node _ _ _)
    | node l r =>
      simp only [Tree.leaves, List.mem_append]
      cases b
      · exact .inl (climb_sound e p l (H.node_inj h).1)
      · exact .inr (climb_sound e p r (H.node_inj h).2)

end HashFn

end MarginModel
