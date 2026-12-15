/- Proofs: interface entries and Merkle openings. -/
import MarginModel.Protocol

namespace MarginModel

/-- Public theorem entries carry no proof: what is published does not depend on proofs. -/
theorem entryOf_public_thm {d : Decl} (h : d.isThm = true) : (entryOf true d).body = none := by
  simp [entryOf, h]

theorem Tree.mem_leaves_ofList {e : Entry} : ∀ {l : List Entry}, e ∈ (Tree.ofList l).leaves ↔ e ∈ l
  | [] => by simp [Tree.ofList, Tree.leaves]
  | x :: xs => by
    simp [Tree.ofList, Tree.leaves, Tree.mem_leaves_ofList (l := xs)]

namespace HashFn

variable (H : HashFn)

/-- **Openings are sound.** If an audit path takes the hash of `e` to the root of `t`,
then `e` is an entry of `t`. -/
theorem climb_sound (e : Entry) : ∀ (p : List (Bool × ℕ)) (t : Tree),
    H.climb p (H.leaf e) = H.root t → e ∈ t.leaves
  | [], t, h => by
    cases t with
    | empty => exact absurd h.symm (H.empty_ne_leaf e)
    | leaf e' => simp [climb, root] at h; simp [Tree.leaves, H.leaf_inj h]
    | node l r => exact absurd h (H.leaf_ne_node _ _ _)
  | (b, s) :: p, t, h => by
    cases t with
    | empty => cases b <;> exact absurd h.symm (H.empty_ne_node _ _)
    | leaf e' => cases b <;> exact absurd h.symm (H.leaf_ne_node _ _ _)
    | node l r =>
      simp only [Tree.leaves, List.mem_append]
      cases b
      · exact .inl (climb_sound e p l (H.node_inj h).1)
      · exact .inr (climb_sound e p r (H.node_inj h).2)

end HashFn

end MarginModel
