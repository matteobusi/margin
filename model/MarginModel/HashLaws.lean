/-
# What the protocol assumes of hashing (A2)

One definition, shared by the model and the formats: the model's `HashFn` is
`HashLaws Hash (Leaf σ)` (hashes as atoms, leaves of any syntax). It is an idealization:
no function from unbounded inputs to bounded outputs meets it. The formats prove each law
for their hash unless two named inputs collide (`Formats.leaf_inj` and the rest).
-/
module

public import Mathlib.Logic.Function.Basic

@[expose] public section

namespace MarginModel

/-- Hashes of tree nodes, for hash values `H` and leaves `L`, with domain separation:
leaf hashes are injective, node hashes are injective, and hashes of different kinds (leaf,
node, empty tree) never coincide. -/
structure HashLaws (H L : Type) where
  leaf : L → H
  node : H → H → H
  empty : H
  leaf_inj : Function.Injective leaf
  node_inj : ∀ {a b c d}, node a b = node c d → a = c ∧ b = d
  leaf_ne_node : ∀ l a b, leaf l ≠ node a b
  empty_ne_node : ∀ a b, empty ≠ node a b
  empty_ne_leaf : ∀ l, empty ≠ leaf l

end MarginModel
