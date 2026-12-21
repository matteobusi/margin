/-
# Layer 2, part 1: the data

What the abstract protocol (`Abstract/Protocol.lean`) leaves abstract: statements and
declarations, journals, trust lists, and the interface commitments that journals hold.
Messages are the abstract ones over these journals and trust lists (`Msg`).
-/
module

public import MarginModel.Abstract.Protocol

@[expose] public section

namespace MarginModel

open StrandsLean

export Abstract (Principal Image)

instance {n : ℕ} : OfNat Principal n := ⟨⟨n⟩⟩
instance {n : ℕ} : OfNat Image n := ⟨⟨n⟩⟩
@[simp] theorem Abstract.Principal.ofNat (n : ℕ) : (OfNat.ofNat n : Principal) = ⟨n⟩ := rfl
@[simp] theorem Abstract.Image.ofNat (n : ℕ) : (OfNat.ofNat n : Image) = ⟨n⟩ := rfl

/-! ## Data

Each kind of identifier has its own type (principals and images: `Abstract.lean`), so
the model cannot use one for another. All hash values share one type, `Hash`: an
environment root and an interface root are values of the same kind, and the model does
not keep them apart, so an attacker may use one for the other. Names and statements are syntax of any kind
(`Syntax`), read by the protocol only for the names they mention; `Meaning.lean` says
what they mean. -/

/-- A kernel ID; more generally, the ID of a checker (`checked_by` and `env_require`
also name checkers that are not kernels of an image). -/
structure Kernel where
  id : ℕ
  deriving DecidableEq, Repr

/-- A module ID, chosen by its owner. -/
structure Module where
  id : ℕ
  deriving DecidableEq, Repr

/-- A hash value. -/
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

/-- The syntax of statements (`Stmt`) and of bodies (`Term`: values and proofs). The
protocol reads them only for the names they mention, so the syntax is a parameter: the
properties hold for any. -/
structure Syntax where
  /-- Names of declarations. -/
  Name : Type
  Stmt : Type
  Term : Type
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

/-- A declaration: its name (`key(d)`), the other names it defines (an inductive type
also defines its constructors: `names(d)`), its statement (type), its body (value, or
proof of a theorem), whether it is a theorem or an axiom, and its recorded axioms. -/
structure Decl (σ : Syntax) where
  name : σ.Name
  aux : List σ.Name := []
  stmt : σ.Stmt
  body : σ.Term
  isThm : Bool
  /-- Assumed: its statement is taken without checking, its body ignored (an axiom, or
  anything a kernel takes as one). -/
  isAxiom : Bool := false
  /-- Safe: checked in full by the kernels. Kernels check less of a declaration that is
  not safe (it may, for example, be recursive, and so state anything), and never let a
  safe declaration mention one that is not. -/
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

/-- A journal, without `note` (it plays no role here). `uses` holds `(iface_root,
module, owner)` triples; `size` is the number of interface leaves. -/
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

/-- An image's entry in the trust lists: the kernels it contains, its format version
(the version of the protocol it implements), the allowed axioms it was built with (their
name hashes), and its status. -/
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

/-- Trust lists: a sequence number, the time after which they must not be used, the
images and the environment roots. -/
structure TrustLists where
  sequence : ℕ
  notAfter : ℕ
  checkers : List ImageEntry
  envs : List EnvEntry
  deriving DecidableEq, Repr

/-! ## Interface leaves and their commitment -/

/-- An interface leaf: an entry (`entry(d)`: a theorem's statement, anything
else in full), public (final run) or with its leaf's salt (module run). A leaf commits
nothing of a theorem's proof. -/
inductive Leaf (σ : Syntax) where
  | pub : Entry σ → Leaf σ
  | priv : Hash → Entry σ → Leaf σ
  deriving DecidableEq

/-- **Assumption A5 (binding commitments).** How a run commits its interface leaves to
one hash, and how an owner opens one leaf of it. An interface root (`commit`) fixes the
list of leaves (`commit_inj`), and a proof that verifies against the root of a list is for
a leaf of that list (`verify_sound`). Honest owners can open every leaf (`prove_ok`); only
honest completeness uses this.

Binding is all the proofs use. Hiding (A3: a root, and the proofs of other leaves, show
nothing about a leaf whose salt one does not have) is not a field: a symbolic model can
only assume it. Layer 1's P7 (`Refinement.hiding`) states what it gives. -/
structure Commitment (σ : Syntax) where
  /-- A proof that a leaf is in a committed list. -/
  Proof : Type
  commit : List (Leaf σ) → Hash
  verify : Hash → Leaf σ → Proof → Bool
  /-- The owner's proof for leaf `k` of a list. -/
  prove : List (Leaf σ) → ℕ → Option Proof
  commit_inj : Function.Injective commit
  verify_sound : ∀ {ls l p}, verify (commit ls) l p = true → l ∈ ls
  prove_ok : ∀ {ls k l}, ls[k]? = some l → ∃ p, prove ls k = some p ∧ verify (commit ls) l p = true

/-! ## Messages, strands and guests over these journals and trust lists -/

/-- The messages of the abstract protocol, over these journals and trust lists. -/
abbrev Msg : Type := Abstract.Msg Journal TrustLists

namespace Msg
export Abstract.Msg (τ data jr lists seed sealKey priv sig pair zk)
end Msg

/-- Strands over these messages. -/
abbrev Strand : Type := Abstract.Strand Journal TrustLists

/-- Guests over these messages, with private inputs `I`. -/
abbrev Guest (I : Type) : Type := Abstract.Guest Journal TrustLists I

export Abstract (Subterm Plain Purpose approval Pen Honest Space Execution Seen Received Valid
  Authentic Refinement)

end MarginModel
