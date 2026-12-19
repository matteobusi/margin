/-
# Algorithms: the shape of interface trees, and the order of hashes

Layer 1 hashes interface trees of any shape whose leaves are the list (`HashFn.tree`),
and does not order hashes. The bytes fix both:

* the tree is RFC 9162's (`Tree.ofList`): no leaf, one leaf, or the tree of the first
  `split n` leaves and the tree of the rest, where `split n` is the largest power of two
  below `n`. `Link/Tree.lean` shows that it is the tree of the formats;
* hashes are ordered as numbers (`LinearOrder Hash`), and leaves are sorted by name hash.
-/
module

public import MarginModel.Protocol

@[expose] public section

namespace MarginModel

variable {σ : Syntax}

/-- Hashes are ordered as their values are. -/
instance : LinearOrder Hash := LinearOrder.lift' Hash.id Hash.id_injective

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

/-- The tree over the given leaves, shaped as in RFC 9162. -/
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


end MarginModel
