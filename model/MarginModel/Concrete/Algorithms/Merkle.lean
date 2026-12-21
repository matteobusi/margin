/-
# Algorithms: interface commitments as Merkle trees

Layer 2 commits interface leaves with any binding commitment (`Commitment`, A2). Here is
the one the bytes use: a Merkle tree of RFC 9162's shape (`Tree.ofList`) over a hash with
domain separation (`HashFn`, whose laws are `HashLaws`), opened by audit paths.

* `merkle H`: the commitment. Its laws are proved from `HashLaws`: openings are sound
  (`climb_sound`), roots are injective (`root_ofList_inj`), every leaf has a path
  (`pathTo_climb`). So A2 reduces to `HashLaws`, which the formats prove for SHA-256
  unless two named inputs collide.
* `Link/Tree.lean` shows that `Tree.ofList` is the tree of the formats.
* Hashes are ordered as numbers (`LinearOrder Hash`); leaves are sorted by name hash.
-/
module

public import MarginModel.Spec.Meaning
public import MarginModel.Concrete.HashLaws

@[expose] public section

namespace MarginModel

variable {σ : Syntax}

/-- Hashes are ordered as their values are. -/
instance : LinearOrder Hash := LinearOrder.lift' Hash.id Hash.id_injective

/-! ## Trees -/

/-- The shape of a Merkle tree. -/
inductive Tree (σ : Syntax) where
  | empty : Tree σ
  | leaf : Leaf σ → Tree σ
  | node : Tree σ → Tree σ → Tree σ

/-- The leaves of a tree, left to right. -/
def Tree.leaves : Tree σ → List (Leaf σ)
  | .empty => []
  | .leaf l => [l]
  | .node l r => l.leaves ++ r.leaves

/-- Where a tree of `n ≥ 2` leaves splits (RFC 9162): the largest power of two below
`n`. -/
def Tree.split (n : ℕ) : ℕ := go n 1
where
  go : ℕ → ℕ → ℕ
    | 0, k => k
    | f + 1, k => if 2 * k < n then go f (2 * k) else k

/-- The tree of RFC 9162 over the given leaves, built with at most `f` levels. -/
def Tree.build : ℕ → List (Leaf σ) → Tree σ
  | _, [] => .empty
  | _, [l] => .leaf l
  | 0, _ :: _ :: _ => .empty
  | f + 1, a :: b :: r =>
    .node (Tree.build f ((a :: b :: r).take (Tree.split (r.length + 2))))
      (Tree.build f ((a :: b :: r).drop (Tree.split (r.length + 2))))

/-- The tree over the given leaves, shaped as in RFC 9162: no leaf, one leaf, or the tree
of the first `split n` leaves and the tree of the rest. -/
def Tree.ofList (ls : List (Leaf σ)) : Tree σ := Tree.build ls.length ls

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


/-! ## Hashes, roots and audit paths -/

/-- The hash of tree nodes, with domain separation (`HashLaws`): leaf hashes are
injective (a public and a private entry never hash alike), node hashes are injective,
and hashes of different kinds never coincide. -/
structure HashFn (σ : Syntax) extends HashLaws Hash (Leaf σ)

/-- The root of a tree. -/
def HashFn.root (H : HashFn σ) : Tree σ → Hash
  | .empty => H.empty
  | .leaf l => H.leaf l
  | .node l r => H.node (H.root l) (H.root r)

/-- An audit path, from the root down: `(true, s)` means "we are the right child and `s`
is the hash of the left sibling". -/
abbrev Path := List (Bool × Hash)

/-- The root recomputed from a leaf hash and an audit path. -/
def HashFn.climb (H : HashFn σ) : Path → Hash → Hash
  | [], x => x
  | (true, s) :: p, x => H.node s (H.climb p x)
  | (false, s) :: p, x => H.node (H.climb p x) s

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

/-! ## The commitment -/

/-- **Interface commitments as Merkle trees.** The root of the RFC 9162 tree over the
leaves; a proof is an audit path. -/
def merkle (H : HashFn σ) : Commitment σ where
  Proof := Path
  commit ls := H.root (Tree.ofList ls)
  verify r l p := decide (H.climb p (H.leaf l) = r)
  prove ls k := pathTo H (Tree.ofList ls) k
  commit_inj a b h := H.root_ofList_inj a b h
  verify_sound h := by simpa using H.climb_sound _ _ _ (of_decide_eq_true h)
  prove_ok {ls k l} h := by
    obtain ⟨p, hp, hc⟩ := pathTo_climb H (Tree.ofList ls) k l (by simpa using h)
    exact ⟨p, hp, decide_eq_true hc⟩

end MarginModel
