/-
# Link: layer 1's interface root is the bytes' root

Layer 1 hashes trees with any `HashFn`; the formats compute RFC 9162 roots over SHA-256
digests (`Formats.root`). If layer 1's hash is the formats' hash, read through a map `φ`
from digests to layer 1's hash values (a leaf hashes to `φ` of its digest, a node of two
images to `φ` of the formats' node, the empty tree to `φ` of the formats' empty tree),
then layer 1's root of a list of leaves is `φ` of the formats' root of their digests:
the same split points, the same tree (`root_link`).
-/
import MarginModel.Formats.Paths
import MarginModel.Proofs.Merkle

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

/-- Layer 1's split is RFC 9162's, the formats'. -/
theorem split_eq {n : ℕ} (h : 2 ≤ n) : Tree.split n = Formats.split n := by
  obtain ⟨m, hm, h1, h2⟩ := split_go_spec (n := n) n 1 0 rfl (by omega)
    (by have := Nat.lt_two_pow_self (n := n); rw [pow_succ]; omega)
  exact (show Tree.split n = 2 ^ m from hm).trans (Formats.split_eq h1 h2).symm

/-- **Layer 1's root is the bytes' root.** -/
theorem root_link (H : HashFn σ) (sha : Formats.Bytes → Formats.Digest)
    (φ : Formats.Digest → ℕ) (lh : Leaf σ → Formats.Digest)
    (hleaf : ∀ l, H.leaf l = φ (lh l))
    (hnode : ∀ a b, H.node (φ a) (φ b) = φ (Formats.node sha a b))
    (hempty : H.empty = φ (Formats.empty sha)) :
    ∀ (f : ℕ) (ls : List (Leaf σ)), ls.length ≤ f + 1 →
      H.root (Tree.build f ls) = φ (Formats.root sha (ls.map lh))
  | f, [], _ => by cases f <;> simp [Tree.build, HashFn.root, hempty, Formats.root]
  | f, [l], _ => by cases f <;> simp [Tree.build, HashFn.root, hleaf, Formats.root]
  | 0, _ :: _ :: _, h => by simp at h
  | f + 1, a :: b :: r, h => by
    simp only [List.length_cons] at h
    have ⟨h1, h2⟩ := Tree.split_bounds (n := r.length + 2) (by omega)
    have hs := split_eq (n := r.length + 2) (by omega)
    rw [Formats.root]
    simp only [List.length_map, List.length_cons, Tree.build, HashFn.root]
    rw [root_link H sha φ lh hleaf hnode hempty f _ (by simp; omega),
      root_link H sha φ lh hleaf hnode hempty f _ (by simp; omega), hnode,
      dite_eq_right (by omega), ← List.map_take, ← List.map_drop, hs]

theorem root_ofList_link (H : HashFn σ) (sha : Formats.Bytes → Formats.Digest)
    (φ : Formats.Digest → ℕ) (lh : Leaf σ → Formats.Digest)
    (hleaf : ∀ l, H.leaf l = φ (lh l))
    (hnode : ∀ a b, H.node (φ a) (φ b) = φ (Formats.node sha a b))
    (hempty : H.empty = φ (Formats.empty sha)) (ls : List (Leaf σ)) :
    H.root (Tree.ofList ls) = φ (Formats.root sha (ls.map lh)) :=
  root_link H sha φ lh hleaf hnode hempty _ ls (by omega)

end MarginModel.Link
