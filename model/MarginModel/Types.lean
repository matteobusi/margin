/-
Data of Margin's protocol: declarations, interface entries, journals, trust lists, and the
Merkle tree of an interface.
-/
import Mathlib.Logic.Function.Basic
import Mathlib.Data.List.Basic

namespace MarginModel

/-! ### Declarations and interface entries -/

/-- A declaration of a module, abstractly: name, statement (type), body (value or proof),
kind, and recorded axioms. -/
structure Decl where
  name : ℕ
  stmt : ℕ
  body : ℕ
  isThm : Bool
  axioms : List ℕ
  deriving DecidableEq, Repr

/-- An interface entry. A private interface commits to the full declaration; a public one
leaves out the proofs of theorems (`body = none`). -/
structure Entry where
  name : ℕ
  stmt : ℕ
  body : Option ℕ
  isThm : Bool
  axioms : List ℕ
  deriving DecidableEq, Repr

/-- The entry of declaration `d` in a public (`pub = true`) or private interface. -/
def entryOf (pub : Bool) (d : Decl) : Entry where
  name := d.name
  stmt := d.stmt
  body := if pub && d.isThm then none else some d.body
  isThm := d.isThm
  axioms := d.axioms

/-- Public theorem entries carry no proof: what is published does not depend on proofs. -/
theorem entryOf_public_thm {d : Decl} (h : d.isThm = true) : (entryOf true d).body = none := by
  simp [entryOf, h]

/-! ### Journals and trust lists -/

/-- A journal, version 4 (without `version` and `note`, which play no role here).
Roots are hash values. `uses` holds `(iface_root, module, owner)`. -/
structure Journal where
  self : ℕ
  kernels : List ℕ
  env : ℕ
  owner : ℕ
  uses : List (ℕ × ℕ × ℕ)
  module : ℕ
  isPublic : Bool
  iface : ℕ
  deriving DecidableEq, Repr

/-- Trust lists (`checkers.json` and `envs.json` together). A checker entry is an image
with the kernels it contains. -/
structure TrustLists where
  sequence : ℕ
  checkers : List (ℕ × List ℕ)
  envs : List ℕ
  deriving DecidableEq, Repr

/-! ### Merkle trees (RFC 9162 style) -/

/-- The shape of an interface tree. -/
inductive Tree where
  | empty : Tree
  | leaf : Entry → Tree
  | node : Tree → Tree → Tree

/-- The entries of a tree. -/
def Tree.leaves : Tree → List Entry
  | .empty => []
  | .leaf e => [e]
  | .node l r => l.leaves ++ r.leaves

/-- The tree the guest builds from a list of entries. -/
def Tree.ofList : List Entry → Tree
  | [] => .empty
  | e :: es => .node (.leaf e) (Tree.ofList es)

theorem Tree.mem_leaves_ofList {e : Entry} : ∀ {l : List Entry}, e ∈ (Tree.ofList l).leaves ↔ e ∈ l
  | [] => by simp [Tree.ofList, Tree.leaves]
  | x :: xs => by
    simp [Tree.ofList, Tree.leaves, Tree.mem_leaves_ofList (l := xs)]

/-- A hash function for trees with domain separation (the `0x00`/`0x01` prefixes of RFC
9162). Assumption A2: it is injective, and leaf, node and empty hashes never coincide. -/
structure HashFn where
  leaf : Entry → ℕ
  node : ℕ → ℕ → ℕ
  empty : ℕ
  leaf_inj : Function.Injective leaf
  node_inj : ∀ {a b c d}, node a b = node c d → a = c ∧ b = d
  leaf_ne_node : ∀ e a b, leaf e ≠ node a b
  empty_ne_node : ∀ a b, empty ≠ node a b
  empty_ne_leaf : ∀ e, empty ≠ leaf e

namespace HashFn

variable (H : HashFn)

/-- The root of a tree. -/
def root : Tree → ℕ
  | .empty => H.empty
  | .leaf e => H.leaf e
  | .node l r => H.node (root l) (root r)

/-- Recompute a root from a leaf hash and an audit path, listed from the root down;
`(true, s)`: we are the right child and `s` is the left sibling. -/
def climb : List (Bool × ℕ) → ℕ → ℕ
  | [], x => x
  | (true, s) :: p, x => H.node s (climb p x)
  | (false, s) :: p, x => H.node (climb p x) s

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
