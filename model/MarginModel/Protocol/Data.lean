/-
# Refinement 1: the data

What the abstract protocol (`Abstract.lean`) leaves abstract: statements and
declarations, journals, trust lists, and the interface trees whose roots journals commit.
Messages are the abstract ones over these journals and trust lists (`Msg`).
-/
module

public import MarginModel.Protocol.Abstract
public import MarginModel.HashLaws

@[expose] public section

namespace MarginModel

open StrandsLean

export Abstract (Principal Image)

/-! ## Data

Each kind of identifier has its own type (principals and images: `Abstract.lean`), so
the model cannot use one for another. All hash values share one type, `Hash`: in the
bytes, an environment root and an interface root are both 32 free bytes, and only the
domains of the hash (A2) keep them apart. Names and statements are syntax of any kind
(`Syntax`), read by the protocol only for the names they mention; `Meaning.lean` says
what they mean. -/

/-- A kernel ID; more generally, the ID of a checker (`checked_by` and `env_require`
also name checkers that are not kernels of an image, such as Lean's C++ kernel). -/
structure Kernel where
  id : ℕ
  deriving DecidableEq, Repr

/-- A module ID, chosen by its owner. -/
structure Module where
  id : ℕ
  deriving DecidableEq, Repr

/-- A hash value (a SHA-256 digest in the bytes). -/
structure Hash where
  id : ℕ
  deriving DecidableEq, Repr

instance {n : ℕ} : OfNat Kernel n := ⟨⟨n⟩⟩
instance {n : ℕ} : OfNat Module n := ⟨⟨n⟩⟩
instance {n : ℕ} : OfNat Hash n := ⟨⟨n⟩⟩
@[simp] theorem Kernel.ofNat (n : ℕ) : (OfNat.ofNat n : Kernel) = ⟨n⟩ := rfl
@[simp] theorem Module.ofNat (n : ℕ) : (OfNat.ofNat n : Module) = ⟨n⟩ := rfl
@[simp] theorem Hash.ofNat (n : ℕ) : (OfNat.ofNat n : Hash) = ⟨n⟩ := rfl

theorem Hash.id_injective : Function.Injective Hash.id := fun ⟨_⟩ ⟨_⟩ h ↦ by cases h; rfl

/-- Hashes are ordered as their bytes are (leaves are sorted by name hash). -/
instance : LinearOrder Hash := LinearOrder.lift' Hash.id Hash.id_injective

/-- The syntax of statements (`Stmt`) and of bodies (`Term`: values and proofs). The
protocol reads them only for the names they mention, so the syntax is a parameter: the
properties hold for any. Lean's expressions are one instance; `Sanity/Setup.lean` has a
toy one (numbers, names and sums). -/
structure Syntax where
  /-- Names of declarations (in Lean, `Name`; in the bytes, name hashes). -/
  Name : Type
  Stmt : Type
  Term : Type
  /-- The hash of a name: the bytes order leaves by it, and trust lists list axioms by
  it. -/
  nameHash : Name → Hash
  /-- The names a statement mentions. -/
  stmtConsts : Stmt → List Name
  /-- The names a body mentions. -/
  consts : Term → List Name
  [decName : DecidableEq Name]
  [decStmt : DecidableEq Stmt]
  [decTerm : DecidableEq Term]

instance (σ : Syntax) : DecidableEq σ.Name := σ.decName
instance (σ : Syntax) : DecidableEq σ.Stmt := σ.decStmt
instance (σ : Syntax) : DecidableEq σ.Term := σ.decTerm

variable {σ : Syntax}

/-- A declaration: its name (`key(d)`), the other names it defines (an inductive block
defines its types, constructors and recursors: `names(d)`), its statement (type), its
body (value, or proof of a theorem), whether it is a theorem or an axiom, and its
recorded axioms. -/

structure Decl (σ : Syntax) where
  name : σ.Name
  aux : List σ.Name := []
  stmt : σ.Stmt
  body : σ.Term
  isThm : Bool
  /-- Assumed: its statement is taken without checking, its body ignored. In Lean, an axiom
  or a statement form (a kernel takes both as axioms). -/
  isAxiom : Bool := false
  /-- Safe, in Lean's sense: not `unsafe` and not `partial`. Lean's kernel never lets a safe
  declaration mention one that is not, and checks less of those that are not (an `unsafe`
  definition may be recursive, so `unsafe def bad : False := bad` is accepted). -/
  safe : Bool := true
  axioms : List σ.Name
  deriving DecidableEq

/-- What a declaration means, as an interface leaf and an opening show it (`entry(d)`): a
declaration without its proof. `isThm` is its kind: a theorem's entry is its statement,
anything else's the declaration in full. -/
structure Entry (σ : Syntax) where
  name : σ.Name
  aux : List σ.Name := []
  stmt : σ.Stmt
  body : Option σ.Term
  isThm : Bool
  axioms : List σ.Name
  deriving DecidableEq

/-- The names a declaration defines, `key(d)` first. -/
def Decl.names (d : Decl σ) : List σ.Name := d.name :: d.aux

/-- The names an entry defines. -/
def Entry.names (e : Entry σ) : List σ.Name := e.name :: e.aux

/-- The meaning of `d`. A theorem means its statement: any proof will do. An axiom means
its statement. A definition means its statement and its body. -/
def meaning (d : Decl σ) : Entry σ :=
  { name := d.name
    aux := d.aux
    stmt := d.stmt
    body := if d.isThm || d.isAxiom then none else some d.body
    isThm := d.isThm
    axioms := d.axioms }

/-- An entry without its body: a definition opened as its statement only. -/
def Entry.stmtOnly (e : Entry σ) : Entry σ := { e with body := none }

/-- The names an entry mentions. -/
def Entry.refs (e : Entry σ) : List σ.Name :=
  σ.stmtConsts e.stmt ++ match e.body with
    | some b => σ.consts b
    | none => []

/-- Every name a declaration mentions: in its statement, its body, and its proof. -/
def Decl.refs (d : Decl σ) : List σ.Name := σ.stmtConsts d.stmt ++ σ.consts d.body

/-- The names a list of entries defines. -/
def names (E : List (Entry σ)) : List σ.Name := E.flatMap (·.names)

/-- How a list of entries reads names: a name means the first entry that defines it. -/
def resolve (E : List (Entry σ)) (n : σ.Name) : Option (Entry σ) := E.find? (n ∈ ·.names)

/-- `ax(d)`, with names read as `M`: `d` itself if it is an axiom, and the axioms of the
declarations it mentions. -/
def axiomsOf (M : σ.Name → Option (Entry σ)) (d : Decl σ) : List σ.Name :=
  (if d.isAxiom then [d.name] else []) ++ d.refs.flatMap fun n ↦ ((M n).map (·.axioms)).getD []

/-- The cone of the names `roots` in entries `E`: the entries that define a root, and,
transitively, those that define a name a cone entry mentions. Cones follow statements
and definition values (`refs` of entries), never proofs. -/
inductive InCone (E : List (Entry σ)) (roots : List σ.Name) : Entry σ → Prop
  | root {x} : x ∈ E → (∃ n ∈ x.names, n ∈ roots) → InCone E roots x
  | step {x y} : InCone E roots y → x ∈ E → (∃ n ∈ x.names, n ∈ y.refs) → InCone E roots x

/-- Entries in dependency order: each mentions only names of earlier entries, or its
own. -/
def InOrder (E : List (Entry σ)) : Prop :=
  ∀ A e B, E = A ++ e :: B → ∀ n ∈ e.refs, n ∈ e.names ∨ n ∈ names A

/-- A journal (`MJ1`), without `note` (it plays no role here).
`uses` holds `(iface_root, module, owner)` triples; `size` is `iface_size`. -/
structure Journal where
  self : Image
  kernels : List Kernel
  env : Hash
  owner : Principal
  uses : List (Hash × Module × Principal)
  module : Module
  isPublic : Bool
  iface : Hash
  size : ℕ
  deriving DecidableEq, Repr

/-- The status of a trust-list entry. A revoked entry stays listed, so that verifiers
refuse it. -/
inductive Status where
  | accepted | superseded | revoked
  deriving DecidableEq, Repr

/-- An image's entry in the trust lists: the kernels it contains, its format version (`ce1`:
CE, the domains and `Ax`), the allowed axioms it was built with (their name hashes), and its status. -/
structure ImageEntry where
  image : Image
  kernels : List Kernel
  format : ℕ
  axioms : List Hash
  status : Status
  deriving DecidableEq, Repr

/-- An environment's entry in the trust lists: its root, format version, the checkers
that checked it (`checked_by`) and its status. -/
structure EnvEntry where
  root : Hash
  format : ℕ
  checkedBy : List Kernel
  status : Status
  deriving DecidableEq, Repr

/-- Trust lists (`checkers.json` and `envs.json` together): a sequence number, the time
after which they must not be used, the images and the environment roots. -/
structure TrustLists where
  sequence : ℕ
  notAfter : ℕ
  checkers : List ImageEntry
  envs : List EnvEntry
  deriving DecidableEq, Repr

/-! ## Interface trees and their hash -/

/-- A leaf of an interface tree: an entry (`entry(d)`: a theorem's statement, anything
else in full), public (final run) or with its leaf's salt (module run). A leaf commits
nothing of a theorem's proof. -/
inductive Leaf (σ : Syntax) where
  | pub : Entry σ → Leaf σ
  | priv : Hash → Entry σ → Leaf σ
  deriving DecidableEq

/-- The shape of an interface tree. -/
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

/-- **Assumption A2.** The hash of interface trees, with domain separation (`HashLaws`,
in `HashLaws.lean`): leaf hashes are injective (a public and a private entry never hash
alike), node hashes are injective, and hashes of different kinds never coincide. The
formats satisfy each law unless two of the inputs involved collide (`Formats.leaf_inj`
and the rest): A2 is "nobody finds a collision among the inputs the protocol hashes". -/
structure HashFn (σ : Syntax) extends HashLaws Hash (Leaf σ) where
  /-- `s_k = H("ce1/leaf-salt" ‖ salt ‖ k)`: the salt of leaf `k` of a private interface
  whose run has salt `salt`. -/
  leafSalt : ℕ → ℕ → Hash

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

/-! ## Messages, strands and guests over these journals and trust lists -/

/-- The messages of the abstract protocol, over these journals and trust lists. -/
abbrev Msg : Type := Abstract.Msg Journal TrustLists

namespace Msg
export Abstract.Msg (τ data jr lists sec salt leafSalt priv sig pair zk)
end Msg

/-- Strands over these messages. -/
abbrev Strand : Type := Abstract.Strand Journal TrustLists

/-- Guests over these messages. -/
abbrev Guest : Type := Abstract.Guest Journal TrustLists

export Abstract (Subterm Plain Purpose approval Pen Honest Space Execution Seen Received Valid
  Preserves)

end MarginModel
