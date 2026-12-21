/-
# Link: the algorithms' Merkle tree is the bytes' tree

The algorithms commit interface leaves as the root of `Tree.ofList` with any `HashFn`
(`Algorithms.merkle`); the formats compute RFC 9162 roots over SHA-256 digests
(`Formats.root`). Both are folds of the same tree: the algorithms' with their hashes
(`HashFn.root_fold`), the formats' with SHA-256
(`root_ofList_link`). The split points are the same (`split_eq`).
-/
module

public import MarginModel.Concrete.Formats.Paths
public import MarginModel.Spec.Proofs.Leaves
public import MarginModel.Concrete.Algorithms.Merkle

@[expose] public section

namespace MarginModel.Link

open MarginModel

variable {σ : Syntax}

theorem split_go_spec {n : ℕ} : ∀ (f k j : ℕ), k = 2 ^ j → k < n → n ≤ 2 ^ (f + 1) * k →
    ∃ m, Tree.split.go n f k = 2 ^ m ∧ 2 ^ m < n ∧ n ≤ 2 * 2 ^ m
  | 0, k, j, hk, h1, h2 => ⟨j, hk, hk ▸ h1, by simpa [hk] using h2⟩
  | f + 1, k, j, hk, h1, h2 => by
    simp only [Tree.split.go]
    split
    · exact split_go_spec f (2 * k) (j + 1) (by rw [hk, pow_succ, Nat.mul_comm]) (by omega)
        (by rw [pow_succ, Nat.mul_assoc] at h2; exact h2)
    · exact ⟨j, hk, hk ▸ h1, by rw [← hk]; omega⟩

/-- The algorithms' split is RFC 9162's, the formats'. -/
theorem split_eq {n : ℕ} (h : 2 ≤ n) : Tree.split n = Formats.split n := by
  obtain ⟨m, hm, h1, h2⟩ := split_go_spec (n := n) n 1 0 rfl (by omega)
    (by have := Nat.lt_two_pow_self (n := n); rw [pow_succ]; omega)
  exact (show Tree.split n = 2 ^ m from hm).trans (Formats.split_eq h1 h2).symm

/-- A tree folded with a leaf function, a node function and a value for the empty tree.
The Merkle commitment's root is its fold with its hashes (`HashFn.root_fold`). -/
def _root_.MarginModel.Tree.fold {α : Type} (lf : Leaf σ → α) (nd : α → α → α) (em : α) : Tree σ → α
  | .empty => em
  | .leaf l => lf l
  | .node l r => nd (Tree.fold lf nd em l) (Tree.fold lf nd em r)

theorem _root_.MarginModel.HashFn.root_fold (H : HashFn σ) (t : Tree σ) : H.root t = t.fold H.leaf H.node H.empty := by
  induction t with
  | empty => rfl
  | leaf l => rfl
  | node l r ihl ihr => simp only [HashFn.root, Tree.fold, ihl, ihr]

theorem root_build (sha : Formats.Bytes → Formats.Digest) (lh : Leaf σ → Formats.Digest) :
    ∀ (f : ℕ) (ls : List (Leaf σ)), ls.length ≤ f + 1 →
      Formats.root sha (ls.map lh) = (Tree.build f ls).fold lh (Formats.node sha) (Formats.empty sha)
  | f, [], _ => by cases f <;> simp [Tree.build, Tree.fold, Formats.root]
  | f, [l], _ => by cases f <;> simp [Tree.build, Tree.fold, Formats.root]
  | 0, _ :: _ :: _, h => by simp at h
  | f + 1, a :: b :: r, h => by
    simp only [List.length_cons] at h
    have ⟨h1, h2⟩ := Tree.split_bounds (n := r.length + 2) (by omega)
    have hs := split_eq (n := r.length + 2) (by omega)
    rw [Formats.root]
    simp only [List.length_map, List.length_cons, Tree.build, Tree.fold]
    rw [dite_eq_right (by omega), ← List.map_take, ← List.map_drop,
      show Formats.split (r.length + 1 + 1) = Tree.split (r.length + 2) from hs.symm,
      root_build sha lh f _ (by simp; omega), root_build sha lh f _ (by simp; omega)]

/-- **The bytes' root is the algorithms' tree, hashed with the formats' hashes:** RFC 9162's
root over the leaf digests is the fold of `Tree.ofList` with the formats' leaf,
node and empty-tree hashes; the Merkle commitment's root is its fold with its own
(`root_fold`). The
two trees are the same; only the hash differs. -/
theorem root_ofList_link (sha : Formats.Bytes → Formats.Digest) (lh : Leaf σ → Formats.Digest)
    (ls : List (Leaf σ)) :
    Formats.root sha (ls.map lh) = (Tree.ofList ls).fold lh (Formats.node sha) (Formats.empty sha) :=
  root_build sha lh _ ls (by omega)

end MarginModel.Link
