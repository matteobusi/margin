/-
# Layer 4, part 1: what the core assumes of its host

The Rust core (`core/src`) gets from outside one trait, `Host`: the syntax of
declarations, the hashes, the kernels, and what the zkVM and the signature scheme say.
**`Host.Correct` is all that the proofs assume of an implementation**; `Ideal` is what it
is compared with.

Every assumption has the form "if the function returns `r`, then `r` is …". A function of
the host may fail or not return: then there is no journal, or no acceptance.

Nothing is assumed of `hash_leaf_order` and `hash_name`'s use as an order (the order of
the leaves is a format rule: no property rests on it), nor of what the verifier's
`receipt` says (that the verifier has a receipt is A1).
-/
module

public import MarginCore.Extracted
public import MarginModel.Spec.Refinement
public import MarginModel.Concrete.Algorithms.Merkle
public import MarginModel.Concrete.Formats.Hash

@[expose] public section

namespace MarginCore

open Aeneas Aeneas.Std Result StrandsLean
open MarginModel hiding Input Opening Source
open MarginModel.Formats (DeclForm)
open margin_core

variable {N E T : Type} [DeclForm N E T]

/-! ## Declarations, as layer 2 reads them -/

/-- Layer 2's syntax, for names `N` and declarations `T`: a statement is a statement form,
a body a declaration in full. -/
noncomputable abbrev syn (N E T : Type) [DeclForm N E T] : Syntax :=
  open Classical in
  { Name := N
    Stmt := T
    Term := T
    stmtConsts := DeclForm.refs
    consts := DeclForm.refs }

/-- Declaration `d`, which defines `names` and has axioms `ax`, as a declaration of
layer 2. -/
noncomputable def declOf (d : T) (names ax : List N) : Decl (syn N E T) where
  «name» := DeclForm.key d
  aux := names.tail
  stmt := DeclForm.header d
  body := d
  isThm := DeclForm.kind d == .thm
  isAxiom := DeclForm.assumed d
  safe := DeclForm.safe d
  axioms := ax

/-- The entry that a leaf with declaration `d` and axioms `ax` shows. -/
noncomputable def entryOf (d : T) (ax : List N) : Entry (syn N E T) := meaning (declOf d (DeclForm.names d) ax)

/-- An item of the core, as an entry of layer 2. -/
noncomputable def itemEntry (x : data.Item N T) : Entry (syn N E T) :=
  meaning (declOf x.decl x.names.val x.axioms.val)

/-! ## The ideal host -/

/-- **What the host's values stand for.** `D`, `K`, `M` are the core's digests, kernel IDs
and module IDs; each is a value of layer 2, and different ones are different values. The
hashes are ideal (A5): injective, and those of tree nodes with domain separation
(`HashFn`). SHA-256 is not: the formats prove each law for it unless two named inputs
collide (`Concrete/Formats`). -/
structure Ideal (N E T D K M : Type) [DeclForm N E T] where
  digest : D → Hash
  kernel : K → Kernel
  module : M → Module
  digest_inj : Function.Injective digest
  module_inj : Function.Injective module
  /-- The allowed axioms, and the standard declarations of the built-in names. -/
  Ax : List N
  builtins : List (Decl (syn N E T))
  /-- The hash of interface leaves and tree nodes (A5). -/
  tree : HashFn (syn N E T)
  leafSalt : Hash → ℕ → Hash
  nameHash : N → Hash
  declHash : T → Hash
  /-- A leaf of an environment's declaration tree: of the header, the hash of the full
  declaration, the axioms and the names. -/
  envDecl : T → Hash → List N → List N → Hash
  /-- A leaf of its name tree: a name's hash, and its declaration's key's. -/
  envName : Hash → Hash → Hash
  envRoot : Hash → ℕ → Hash → ℕ → Hash
  decl_inj : Function.Injective declHash
  envDecl_inj : ∀ {h x a n h' x' a' n'}, envDecl h x a n = envDecl h' x' a' n' →
    h = h' ∧ x = x' ∧ a = a' ∧ n = n'
  envName_inj : ∀ {a b a' b'}, envName a b = envName a' b' → a = a' ∧ b = b'
  envRoot_inj : ∀ {a n b m a' n' b' m'}, envRoot a n b m = envRoot a' n' b' m' →
    a = a' ∧ n = n' ∧ b = b' ∧ m = m'
  /-- The order of `uses` in a journal. -/
  useLt : Hash × Module × Principal → Hash × Module × Principal → Prop
  useLt_trans : ∀ {a b c}, useLt a b → useLt b c → useLt a c
  useLt_irrefl : ∀ a, ¬ useLt a a

variable {S D K M : Type}

namespace Ideal

variable (W : Ideal N E T D K M)

def image (d : D) : Image := ⟨(W.digest d).id⟩
def principal (d : D) : Principal := ⟨(W.digest d).id⟩
def use (u : data.Use D M) : Hash × Module × Principal :=
  (W.digest u.iface, W.module u.module, W.principal u.owner)

/-- A journal of the core, as a journal of layer 2 (which has no `note`). -/
def journal (j : data.Journal D K M) : Journal where
  self := W.image j.self_id
  kernels := j.kernels.val.map W.kernel
  env := W.digest j.env
  owner := W.principal j.owner
  uses := j.uses.val.map W.use
  module := W.module j.module
  isPublic := j.is_public
  iface := W.digest j.iface
  size := j.size.val

def status : data.Status → Status
  | .Accepted => .accepted
  | .Superseded => .superseded
  | .Revoked => .revoked

def imageEntry (c : data.ImageEntry D K) : ImageEntry where
  image := W.image c.image
  kernels := c.kernels.val.map W.kernel
  format := c.format.val
  axioms := c.axioms.val.map W.digest
  status := status c.status

def envEntry (e : data.EnvEntry D K) : EnvEntry where
  root := W.digest e.root
  format := e.format.val
  checkedBy := e.checked_by.val.map W.kernel
  status := status e.status

/-- Trust lists of the core, as those of layer 2. -/
def lists (l : data.TrustLists D K) : TrustLists where
  sequence := l.sequence.val
  notAfter := l.not_after.val
  checkers := l.images.val.map W.imageEntry
  envs := l.envs.val.map W.envEntry

end Ideal

def purpose : data.Purpose → Purpose
  | .Publish => .publish
  | .Cite => .cite

/-! ## The assumptions -/

/-- What `Correct` assumes besides the hashes: the host's syntax functions compute what
`DeclForm` says, and its comparisons compare. -/
structure Basics (H : host.Host S N T D K M) (Ax : List N) (builtins : List (Decl (syn N E T))) :
    Prop where
  -- The syntax.
  name_eq : ∀ {a b r}, H.name_eq a b = ok r → (r = true ↔ a = b)
  key : ∀ {d n}, H.key d = ok n → n = DeclForm.key d
  names : ∀ {d l}, H.names d = ok l → l.val = DeclForm.names d
  refs : ∀ {d l}, H.refs d = ok l → ∀ n, n ∈ l.val ↔ n ∈ DeclForm.refs d
  is_entry : ∀ {d e}, H.is_entry d e = ok true → e = DeclForm.entry d
  is_statement : ∀ {d}, H.is_statement d = ok true → DeclForm.isStmt d = true
  is_safe : ∀ {d}, H.is_safe d = ok true → DeclForm.safe d = true
  is_module_kind : ∀ {d}, H.is_module_kind d = ok true →
    DeclForm.assumed d = false ∧ DeclForm.safe d = true
  allowed_axioms : ∀ {l}, H.allowed_axioms = ok l → l.val = Ax
  builtin_names : ∀ {l}, H.builtin_names = ok l → ∀ d ∈ builtins, ∀ n ∈ d.names, n ∈ l.val
  -- Comparisons.
  digest_eq : ∀ {a b r}, H.digest_eq a b = ok r → (r = true ↔ a = b)
  kernel_eq : ∀ {a b r}, H.kernel_eq a b = ok r → (r = true ↔ a = b)
  module_eq : ∀ {a b r}, H.module_eq a b = ok r → (r = true ↔ a = b)

/-- **Host `H` is correct**: its functions compute what `W` and `DeclForm` say. This is
about code only; `Says` is about receipts and signatures. A hash of 32 bytes meets the
hash fields only on inputs that do not collide: see `Hashing.lean`. -/
structure Correct (H : host.Host S N T D K M) (W : Ideal N E T D K M) : Prop
    extends Basics H W.Ax W.builtins where
  digest_lt : ∀ {a b}, H.digest_lt a b = ok true → W.digest a < W.digest b
  hash_empty : ∀ {r}, H.hash_empty = ok r → W.digest r = W.tree.empty
  hash_node : ∀ {a b r}, H.hash_node a b = ok r →
    W.digest r = W.tree.node (W.digest a) (W.digest b)
  hash_name : ∀ {n r}, H.hash_name n = ok r → W.digest r = W.nameHash n
  hash_leaf_salt : ∀ {s i r}, H.hash_leaf_salt s i = ok r →
    W.digest r = W.leafSalt (W.digest s) i.val
  hash_private_leaf : ∀ {s d a r}, H.hash_private_leaf s d a = ok r → DeclForm.entry d = d →
    W.digest r = W.tree.leaf (.priv (W.digest s) (entryOf d a.val))
  hash_public_leaf : ∀ {d a r}, H.hash_public_leaf d a = ok r → DeclForm.entry d = d →
    W.digest r = W.tree.leaf (.pub (entryOf d a.val))
  hash_env_decl : ∀ {d a n r}, H.hash_env_decl d a n = ok r →
    W.digest r = W.envDecl (DeclForm.header d) (W.declHash d) a.val n.val
  hash_env_statement : ∀ {h x a n r}, H.hash_env_statement h x a n = ok r →
    W.digest r = W.envDecl h (W.digest x) a.val n.val
  hash_env_name : ∀ {a b r}, H.hash_env_name a b = ok r →
    W.digest r = W.envName (W.digest a) (W.digest b)
  hash_env_root : ∀ {a n b m r}, H.hash_env_root a n b m = ok r →
    W.digest r = W.envRoot (W.digest a) n.val (W.digest b) m.val
  use_lt : ∀ {a b}, H.use_lt a b = ok true → W.useLt (W.use a) (W.use b)

/-- **Host value `h` says only what messages `w` show** (A1, A2): it takes a receipt as
verified, or a signature as valid, only if it is in `w`. -/
structure Says (H : host.Host S N T D K M) (W : Ideal N E T D K M) (h : S) (w : Msg) : Prop where
  receipt : ∀ {j}, H.receipt h j = ok true → Msg.zk (W.image j.self_id) (.jr (W.journal j)) ⊏ w
  approved : ∀ {o p j}, H.approved h o p j = ok true →
    Msg.sig (W.principal o) (approval (purpose p) (W.journal j)) ⊏ w
  lists_signed : ∀ {k l}, H.lists_signed h k l = ok true →
    Msg.sig (W.principal k) (.lists (W.lists l)) ⊏ w

end MarginCore
