/-
# Margin's protocol: the model

This file is the whole model. It has every definition that the properties in
`Properties.lean` depend on, in reading order, and no proofs. To audit the model, read
this file, then `Properties.lean`. `Sanity.lean` shows the properties are not vacuous and
that each check is needed; `Proofs/` holds the proofs and needs no reading.

Contents:

1. Data: statements, declarations and what they mean, journals, trust lists.
2. Interface trees and their hash (assumption A2).
3. Messages; the receipt `zk i j` (assumption A1).
4. Guests: what an image may commit.
5. Roles: the attacker, signers, provers, verifiers (assumption A3); executions.
6. What Margin's image checks, one check at a time (assumption A5).
7. What the verifier checks, one check at a time; trusted lists (assumption A4).
8. What statements mean (A8); kernels: how they resolve names (A6), when they are sound
   (A7, with statement-only openings: A9).
9. The conclusions: good trees of runs, leaves that mean what was checked.

**How the pieces connect.** Sections 3–5 are the strand space: who can send what. A receipt
`zk i j` can only be made by `prove` or by an honest prover, and both need `G.Run i w j`
for the guest `G` of the execution. The properties take `G` to be `guest P Good` (section
6): an image in `Good` commits only what its checks allow. The verifier is a strand that
receives a receipt; what it checks (`VAccepts`, section 7) is a hypothesis of the
properties about what it received. Sections 8–9 name what the properties conclude.

Where `docs/protocol.md` and this file differ, this file is what is proved.
-/
module

public import StrandsLean.Common.EmbeddedTraceStrands
public import StrandsLean.Common.Bundles
public import MarginModel.HashLaws

@[expose] public section

namespace MarginModel

open StrandsLean

/-! ## 1. Data

Principals, images, kernels, names and hash values are natural numbers. Statements are
syntax of any kind (`Syntax`), read by the protocol only for the names they mention;
section 8 says what they mean. -/

/-- The syntax of statements (`Stmt`) and of bodies (`Term`: values and proofs). The
protocol reads them only for the names they mention, so the syntax is a parameter: the
properties hold for any. Lean's expressions are one instance; `Sanity/Setup.lean` has a
toy one (numbers, names and sums). -/
structure Syntax where
  Stmt : Type
  Term : Type
  /-- The names a statement mentions. -/
  stmtConsts : Stmt → List ℕ
  /-- The names a body mentions. -/
  consts : Term → List ℕ
  [decStmt : DecidableEq Stmt]
  [decTerm : DecidableEq Term]

instance (σ : Syntax) : DecidableEq σ.Stmt := σ.decStmt
instance (σ : Syntax) : DecidableEq σ.Term := σ.decTerm

variable {σ : Syntax}

/-- A declaration: its name (`key(d)`), the other names it defines (an inductive block
defines its types, constructors and recursors: `names(d)`), its statement (type), its
body (value, or proof of a theorem), whether it is a theorem or an axiom, and its
recorded axioms. -/
structure Decl (σ : Syntax) where
  name : ℕ
  aux : List ℕ := []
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
  axioms : List ℕ
  deriving DecidableEq

/-- What a declaration means, as an interface leaf and an opening show it (`entry(d)`): a
declaration without its proof. `isThm` is its kind: a theorem's entry is its statement,
anything else's the declaration in full. -/
structure Entry (σ : Syntax) where
  name : ℕ
  aux : List ℕ := []
  stmt : σ.Stmt
  body : Option σ.Term
  isThm : Bool
  axioms : List ℕ
  deriving DecidableEq

/-- The names a declaration defines, `key(d)` first. -/
def Decl.names (d : Decl σ) : List ℕ := d.name :: d.aux

/-- The names an entry defines. -/
def Entry.names (e : Entry σ) : List ℕ := e.name :: e.aux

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
def Entry.refs (e : Entry σ) : List ℕ :=
  σ.stmtConsts e.stmt ++ match e.body with
    | some b => σ.consts b
    | none => []

/-- Every name a declaration mentions: in its statement, its body, and its proof. -/
def Decl.refs (d : Decl σ) : List ℕ := σ.stmtConsts d.stmt ++ σ.consts d.body

/-- The names a list of entries defines. -/
def names (E : List (Entry σ)) : List ℕ := E.flatMap (·.names)

/-- How a list of entries reads names: a name means the first entry that defines it. -/
def resolve (E : List (Entry σ)) (n : ℕ) : Option (Entry σ) := E.find? (n ∈ ·.names)

/-- `ax(d)`, with names read as `M`: `d` itself if it is an axiom, and the axioms of the
declarations it mentions. -/
def axiomsOf (M : ℕ → Option (Entry σ)) (d : Decl σ) : List ℕ :=
  (if d.isAxiom then [d.name] else []) ++ d.refs.flatMap fun n ↦ ((M n).map (·.axioms)).getD []

/-- The cone of the names `roots` in entries `E`: the entries that define a root, and,
transitively, those that define a name a cone entry mentions. Cones follow statements
and definition values (`refs` of entries), never proofs. -/
inductive InCone (E : List (Entry σ)) (roots : List ℕ) : Entry σ → Prop
  | root {x} : x ∈ E → (∃ n ∈ x.names, n ∈ roots) → InCone E roots x
  | step {x y} : InCone E roots y → x ∈ E → (∃ n ∈ x.names, n ∈ y.refs) → InCone E roots x

/-- Entries in dependency order: each mentions only names of earlier entries, or its
own. -/
def InOrder (E : List (Entry σ)) : Prop :=
  ∀ A e B, E = A ++ e :: B → ∀ n ∈ e.refs, n ∈ e.names ∨ n ∈ names A

/-- A journal (`MJ1`), without `note` (it plays no role here).
`uses` holds `(iface_root, module, owner)` triples; `size` is `iface_size`. -/
structure Journal where
  self : ℕ
  kernels : List ℕ
  env : ℕ
  owner : ℕ
  uses : List (ℕ × ℕ × ℕ)
  module : ℕ
  isPublic : Bool
  iface : ℕ
  size : ℕ
  deriving DecidableEq, Repr

/-- The status of a trust-list entry. A revoked entry stays listed, so that verifiers
refuse it. -/
inductive Status where
  | accepted | superseded | revoked
  deriving DecidableEq, Repr

/-- An image's entry in the trust lists: the kernels it contains, its format version (`ce1`:
CE, the domains and `Ax`), the allowed axioms it was built with, and its status. -/
structure ImageEntry where
  image : ℕ
  kernels : List ℕ
  format : ℕ
  axioms : List ℕ
  status : Status
  deriving DecidableEq, Repr

/-- An environment's entry in the trust lists: its root, format version, the checkers
that checked it (`checked_by`) and its status. -/
structure EnvEntry where
  root : ℕ
  format : ℕ
  checkedBy : List ℕ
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

/-! ## 2. Interface trees and their hash -/

/-- A leaf of an interface tree: an entry (`entry(d)`: a theorem's statement, anything
else in full), public (final run) or with its leaf's salt (module run). A leaf commits
nothing of a theorem's proof. -/
inductive Leaf (σ : Syntax) where
  | pub : Entry σ → Leaf σ
  | priv : ℕ → Entry σ → Leaf σ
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
structure HashFn (σ : Syntax) extends HashLaws ℕ (Leaf σ) where
  /-- `s_k = H("ce1/leaf-salt" ‖ salt ‖ k)`: the salt of leaf `k` of a private interface
  whose run has salt `salt`. -/
  leafSalt : ℕ → ℕ → ℕ

/-- The root of a tree. -/
def HashFn.root (H : HashFn σ) : Tree σ → ℕ
  | .empty => H.empty
  | .leaf l => H.leaf l
  | .node l r => H.node (H.root l) (H.root r)

/-- An audit path, from the root down: `(true, s)` means "we are the right child and `s`
is the hash of the left sibling". -/
abbrev Path := List (Bool × ℕ)

/-- The root recomputed from a leaf hash and an audit path. -/
def HashFn.climb (H : HashFn σ) : Path → ℕ → ℕ
  | [], x => x
  | (true, s) :: p, x => H.node s (H.climb p x)
  | (false, s) :: p, x => H.node (H.climb p x) s

/-! ## 3. Messages -/

/-- Messages. -/
inductive Msg where
  /-- The void term (StrandsLean needs one; never in a trace). -/
  | τ : Msg
  /-- Public data: hash values, names, image IDs. -/
  | data : ℕ → Msg
  /-- A journal (bytes). -/
  | jr : Journal → Msg
  /-- Trust lists (bytes). -/
  | lists : TrustLists → Msg
  /-- A secret atom: a proof that a prover keeps. -/
  | sec : ℕ → Msg
  /-- The salt of a module run (32 random bytes), which its owner keeps. -/
  | salt : ℕ → Msg
  /-- `leafSalt m k`: the salt `s_k` of leaf `k` of the run with salt `m`. A hash: it
  shows neither `m` nor `k`'s other leaves. -/
  | leafSalt : ℕ → ℕ → Msg
  /-- The signing key of principal `a`. -/
  | priv : ℕ → Msg
  /-- The signature of principal `a` on `m` (ML-DSA-87). It does not hide `m`. -/
  | sig : ℕ → Msg → Msg
  /-- Pairing. -/
  | pair : Msg → Msg → Msg
  /-- A receipt: image `i` ran on some witness and committed journal `j`. -/
  | zk : ℕ → Msg → Msg
  deriving DecidableEq

/-- Subterms: what is visible inside a message.

**Assumption A1 (zero knowledge).** The subterms of `zk i j` are itself and the subterms
of `j`. The witness is not a subterm: a receipt shows its journal and nothing else.
(Knowledge soundness, the other half of A1, is the `prove` rule of the attacker: a
receipt is made only from a witness.) -/
def Subterm (a : Msg) : Msg → Prop
  | .sig k m => a = .sig k m ∨ Subterm a m
  | .pair g h => a = .pair g h ∨ Subterm a g ∨ Subterm a h
  | .zk i j => a = .zk i j ∨ Subterm a j
  | b => a = b

instance instDecidableSubterm (a : Msg) : (b : Msg) → Decidable (Subterm a b)
  | .τ | .data _ | .jr _ | .lists _ | .sec _ | .salt _ | .leafSalt _ _ | .priv _ =>
    inferInstanceAs (Decidable (a = _))
  | .sig _ m =>
    have := instDecidableSubterm a m
    inferInstanceAs (Decidable (_ ∨ _))
  | .pair g h =>
    have := instDecidableSubterm a g
    have := instDecidableSubterm a h
    inferInstanceAs (Decidable (_ ∨ _ ∨ _))
  | .zk _ j =>
    have := instDecidableSubterm a j
    inferInstanceAs (Decidable (_ ∨ _))

/-- The two purposes of an owner's approval, each its own signing domain
(`ce1/publish/v1`, `ce1/cite/v1`): publishing a final journal, and letting another owner
build on a module journal. -/
inductive Purpose where
  | publish | cite
  deriving DecidableEq

/-- What an owner signs to approve journal `J` for purpose `p`: the domain, then the
journal. -/
def approval (p : Purpose) (J : Journal) : Msg :=
  .pair (.data (match p with | .publish => 0 | .cite => 1)) (.jr J)

/-- Messages are StrandsLean terms; `a ⊏ b` is `Subterm a b`. -/
instance : TermSig Msg where
  subterm := Subterm
  τ := .τ

/-- A strand: an identifier and a trace of sent (`⊕`) and received (`⊖`) messages. -/
abbrev Strand : Type := EmbeddedTraceStrand Msg

/-- Plain data: what journals and trust lists are made of (bytes). -/
def Plain : Msg → Prop
  | .data _ | .jr _ | .lists _ => True
  | .pair g h => Plain g ∧ Plain h
  | _ => False

/-! ## 4. Guests

A guest is a relation `Run i w j`: "image `i`, run on witness `w`, commits `j`". Any image
may be run, the attacker's own included; the only fact about all images is that a
journal is bytes. Section 6 says what Margin's image commits. -/

structure Guest where
  Run : ℕ → Msg → Msg → Prop
  run_plain : ∀ {i w j}, Run i w j → Plain j

/-! ## 5. Roles -/

/-- The attacker (penetrator strands). `KP a`: the key of `a` is compromised.

**Assumption A3 (unforgeable signatures).** The only way to make `sig a m` is `sign`,
which needs `priv a`; only `key` emits `priv a`, and only when `a` is compromised. -/
inductive Pen (G : Guest) (KP : ℕ → Prop) : Strand → Prop
  /-- Say any data, journal or trust list. -/
  | data (d i : ℕ) : Pen G KP (i, [⊕ .data d])
  | jr (J : Journal) (i : ℕ) : Pen G KP (i, [⊕ .jr J])
  | lists (L : TrustLists) (i : ℕ) : Pen G KP (i, [⊕ .lists L])
  /-- Drop, copy, pair and split messages. -/
  | flush (g : Msg) (i : ℕ) : Pen G KP (i, [⊖ g])
  | tee (g : Msg) (i : ℕ) : Pen G KP (i, [⊖ g, ⊕ g, ⊕ g])
  | cat (g h : Msg) (i : ℕ) : Pen G KP (i, [⊖ g, ⊖ h, ⊕ .pair g h])
  | sep (g h : Msg) (i : ℕ) : Pen G KP (i, [⊖ .pair g h, ⊕ g, ⊕ h])
  /-- Use the key of a compromised principal; sign with any key it has. -/
  | key (a i : ℕ) : KP a → Pen G KP (i, [⊕ .priv a])
  | sign (a : ℕ) (m : Msg) (i : ℕ) : Pen G KP (i, [⊖ .priv a, ⊖ m, ⊕ .sig a m])
  /-- Compute the salt of any leaf from a run's salt. -/
  | leafSalt (m k i : ℕ) : Pen G KP (i, [⊖ .salt m, ⊕ .leafSalt m k])
  /-- Read the message of a signature, the journal of a receipt. -/
  | unsign (a : ℕ) (m : Msg) (i : ℕ) : Pen G KP (i, [⊖ .sig a m, ⊕ m])
  | journal (img : ℕ) (j : Msg) (i : ℕ) : Pen G KP (i, [⊖ .zk img j, ⊕ j])
  /-- Prove: run any image on a witness it has, and make the receipt. -/
  | prove (img : ℕ) (w j : Msg) (i : ℕ) : G.Run img w j → Pen G KP (i, [⊖ w, ⊕ .zk img j])

/-- The honest roles. `Ap a m`: principal `a` decides to sign `m` (an owner approves a
journal; Margin's list key signs trust lists).

* `approve`: a signer signs only what it decides to.
* `prover`: the witness is `pair r x`. `r` (the dependency receipts and approvals it was
  sent) comes from the network; `x` (its proofs, and approvals given to it directly) stays
  private. It holds only genuine approvals, and no receipts, in `x`.
* `verifier`: receives signed trust lists and a receipt. What it checks is `VAccepts`
  (section 7).
* `opening`: an owner opens leaf `k` of its run with salt `m` to someone: the
  leaf's entry and its audit path (bytes, which the attacker may have anyway) and the
  leaf's salt. It may be sent to anyone, compromised principals included. -/
inductive Honest (G : Guest) (Ap : ℕ → Msg → Prop) : Strand → Prop
  | approve (a : ℕ) (m : Msg) (i : ℕ) : Ap a m → Honest G Ap (i, [⊖ m, ⊕ .sig a m])
  | prover (img : ℕ) (r x j : Msg) (i : ℕ) :
      G.Run img (.pair r x) j →
      (∀ a m, Msg.sig a m ⊏ x → Ap a m) →
      (∀ i' d, ¬ Msg.zk i' d ⊏ x) →
      Honest G Ap (i, [⊖ r, ⊕ .zk img j])
  | verifier (sigs : Msg) (img : ℕ) (j : Msg) (i : ℕ) :
      Honest G Ap (i, [⊖ sigs, ⊖ .zk img j])
  | opening (m k : ℕ) (i : ℕ) : Honest G Ap (i, [⊕ .leafSalt m k])

/-- The strand space: every strand of an execution (a bundle) is the attacker's or an
honest role. -/
def Space (G : Guest) (KP : ℕ → Prop) (Ap : ℕ → Msg → Prop) (s : Strand) : Prop :=
  Pen G KP s ∨ Honest G Ap s

/-- An execution: a bundle (a finite, causally well-formed set of strand nodes in which
every message received was sent) whose strands are all attacker or honest strands. -/
def Execution (G : Guest) (KP : ℕ → Prop) (Ap : ℕ → Msg → Prop) (B : Bundle Strand) :
    Prop :=
  IsBundle B ∧ BundleInSS B (Space G KP Ap)

/-- Message `t` is seen in execution `B`: it occurs inside a message sent or received. -/
def Seen (B : Bundle Strand) (t : Msg) : Prop :=
  ∃ n ∈ B, t ⊏ Node.unsTerm n

/-! ## 6. What Margin's image checks -/

/-- The parameters of the model.

* `Accepts k ctx user`: kernel `k` accepts the declarations `user`, added in order after
  the context `ctx` (the meanings of the declarations it is given first).
* `Ax`: the allowed axioms (`propext`, `Quot.sound`, `Classical.choice`).
* `builtins`: the standard declarations of the names kernels compute on without reading
  their declarations (nanoda: `Nat.add`, `Quot.lift`, …), for every kernel.
* `envDecl e n`: the declaration of the environment with root `e` that defines `n`, if
  any. That it is a function is part of A4: an environment's declaration keys are unique
  and its name tree is strictly sorted and lists exactly the names its declarations
  define, so an absence proof shows `envDecl e n = none`.
* `H`: the hash of interface trees (A2).

The parameters are the same for every image in `Good`: `Ax`, CE and so the formats are
fixed by the protocol version (`ce1`), and a verifier accepts an image and an
environment only of its version (A4). -/
structure Params (σ : Syntax) where
  Accepts : ℕ → List (Entry σ) → List (Decl σ) → Prop
  Ax : List ℕ
  builtins : List (Decl σ)
  envDecl : ℕ → ℕ → Option (Decl σ)
  H : HashFn σ

/-- The names kernels compute on without reading their declarations. -/
def Params.builtinNames (P : Params σ) : List ℕ := P.builtins.flatMap (·.names)

/-- Where an opened declaration comes from: a dependency's journal, the leaf's salt, and
the audit path in the dependency's interface. -/
structure Source where
  dep : Journal
  salt : ℕ
  path : Path

/-- A declaration opened in a run, from one or more dependencies (more than one: a
diamond): its entry, which is what the leaf commits (a theorem's statement, a
definition in full, each with its kind). -/
structure Opening (σ : Syntax) where
  entry : Entry σ
  sources : List Source

/-- The private input of a run. -/
structure Input (σ : Syntax) where
  /-- `self_id`: the image required of the dependencies. The guest cannot know its own
  image ID; the verifier checks this field instead. -/
  self : ℕ
  env : ℕ
  /-- The environment declarations given to the kernels. -/
  envOpened : List (Decl σ)
  /-- The names of those given as statements only: the kernels do not see their values
  (most of Mathlib is opened so; A9). -/
  stmtOnly : List ℕ := []
  deps : List Journal
  opened : List (Opening σ)
  /-- The module's own declarations, in order. -/
  user : List (Decl σ)
  kernels : List ℕ
  exports : List ℕ
  /-- The interface: the exports and their cone, as entries. Here any list the checks
  allow; the guest of layer 2 computes it (`Input.withCone`, in `Algorithms/Guest.lean`). -/
  iface : List (Entry σ)
  owner : ℕ
  module : ℕ
  isPublic : Bool
  salt : ℕ

/-- The declarations of a run, as entries: the opened ones, then the module's own. -/
def Input.pool (inp : Input σ) : List (Entry σ) :=
  inp.opened.map (·.entry) ++ inp.user.map meaning

/-- The names the run's declarations define. -/
def Input.names (inp : Input σ) : List ℕ := MarginModel.names inp.pool

/-- The names the run's environment declarations define. -/
def Input.envNames (inp : Input σ) : List ℕ := inp.envOpened.flatMap (·.names)

/-- What the kernels are given of environment declaration `d`: its meaning, or its
statement only. -/
def Input.envEntry (inp : Input σ) (d : Decl σ) : Entry σ :=
  if d.name ∈ inp.stmtOnly then (meaning d).stmtOnly else meaning d

/-- What the kernels are given before the module: the environment declarations, then the
opened ones. -/
def Input.context (inp : Input σ) : List (Entry σ) :=
  inp.envOpened.map inp.envEntry ++ inp.opened.map (·.entry)

/-- The interface tree: public entries in a final run; in a module run, entries, each with
its leaf's salt. -/
def ifaceTree (H : HashFn σ) (inp : Input σ) : Tree σ :=
  if inp.isPublic then Tree.ofList (inp.iface.map .pub)
  else Tree.ofList (inp.iface.mapIdx fun k e ↦ .priv (H.leafSalt inp.salt k) e)

/-- What dependency `d` adds to the `uses` of a run of `owner`: `d` itself and what `d`
uses, except the modules of `owner`. -/
def usesOf (owner : ℕ) (d : Journal) : List (ℕ × ℕ × ℕ) :=
  ((d.iface, d.module, d.owner) :: d.uses).filter (·.2.2 != owner)

/-- The journal a run commits (steps 7 and 8). `kernels` is the chosen kernels intersected
with those of every dependency; `uses` has no duplicates. -/
def out (P : Params σ) (inp : Input σ) : Journal where
  self := inp.self
  kernels := inp.kernels.filter fun k ↦ inp.deps.all fun d ↦ decide (k ∈ d.kernels)
  env := inp.env
  owner := inp.owner
  uses := (inp.deps.flatMap (usesOf inp.owner)).dedup
  module := inp.module
  isPublic := inp.isPublic
  iface := P.H.root (ifaceTree P.H inp)
  size := inp.iface.length

/-- **Openings are closed, in order, for each of their dependencies.** Every name an
opened declaration mentions is an environment name, its own, or the name of an earlier
opening from the same dependency. With `fresh` in every run, every name then means here
what it meant in each run that checked the declaration. -/
def Input.openedClosed (inp : Input σ) : Prop :=
  ∀ A o B, inp.opened = A ++ o :: B → ∀ s ∈ o.sources, ∀ n ∈ o.entry.refs,
    n ∈ inp.envNames ∨ n ∈ o.entry.names ∨
      ∃ o' ∈ A, s.dep ∈ o'.sources.map (·.dep) ∧ n ∈ o'.entry.names

/-- The checks of a run, in the order of `docs/protocol.md`, "Run". -/
inductive Check where
  | envOpened | envClosed
  | depReceipts | depsSameImage | depsSameEnv | depsPrivate | openedOnRoot | openedClosed
  | depsUsed
  | fresh | notReserved | namesUnique
  | userKinds
  | kernelsAccept
  | axiomsOK
  | exportsIn | ifaceCone | coneClosed | coneEnv
  | kernelsNonempty
  | depApprovals | finalApproval
  deriving DecidableEq

/-- What each check requires of input `inp`, on witness `w`. -/
def Check.holds (P : Params σ) (w : Msg) (inp : Input σ) : Check → Prop
  -- 1. The environment openings are safe and on `env_root`, in dependency order. (A4
  -- vouches only for safe declarations.)
  | .envOpened => ∀ d ∈ inp.envOpened, d.safe = true ∧ ∀ n ∈ d.names, P.envDecl inp.env n = some d
  | .envClosed => InOrder (inp.envOpened.map inp.envEntry)
  -- 2. Each dependency's receipt is in the witness; it was made by image `self`, over the
  -- same environment, and is private. Each opening is on the root of each of its
  -- dependencies, and openings are closed.
  | .depReceipts => ∀ d ∈ inp.deps, Msg.zk inp.self (.jr d) ⊏ w
  | .depsSameImage => ∀ d ∈ inp.deps, d.self = inp.self
  | .depsSameEnv => ∀ d ∈ inp.deps, d.env = inp.env
  | .depsPrivate => ∀ d ∈ inp.deps, d.isPublic = false
  | .openedOnRoot => ∀ o ∈ inp.opened, o.sources ≠ [] ∧ ∀ s ∈ o.sources,
      s.dep ∈ inp.deps ∧ P.H.climb s.path (P.H.leaf (.priv s.salt o.entry)) = s.dep.iface
  | .openedClosed => inp.openedClosed
  -- Every dependency has a declaration opened from it.
  | .depsUsed => ∀ d ∈ inp.deps, ∃ o ∈ inp.opened, d ∈ o.sources.map (·.dep)
  -- 3. No name a module declaration defines is an environment name (absence proofs) or a
  -- built-in name; no name is defined twice.
  | .fresh => ∀ d ∈ inp.user, ∀ n ∈ d.names, P.envDecl inp.env n = none
  | .notReserved => ∀ d ∈ inp.user, ∀ n ∈ d.names, n ∉ P.builtinNames
  | .namesUnique => (inp.envNames ++ inp.names).Nodup
  -- 4. Every module declaration is safe (A7 is only about safe modules), and none is
  -- assumed: no axiom, no statement form (K4). (That none is assumed is also implied by
  -- `axiomsOK` and `fresh`: an assumed declaration's own name is in its `ax`, and `Ax`
  -- holds environment names. In Lean it also refuses `Quot` and nested blocks, which the
  -- model does not have.)
  | .userKinds => ∀ d ∈ inp.user, d.isAxiom = false ∧ d.safe = true
  -- 5. Each chosen kernel accepts the module, after the context.
  | .kernelsAccept => ∀ k ∈ inp.kernels, P.Accepts k inp.context inp.user
  -- 6. Each declaration records its `ax(d)`, which has only allowed axioms; a name it
  -- mentions that resolves to nothing refuses the run (fail closed: `ax(d)` cannot skip it).
  | .axiomsOK => ∀ d ∈ inp.user, let M := resolve (inp.context ++ inp.user.map meaning)
      let A := axiomsOf M d
      A ⊆ d.axioms ∧ d.axioms ⊆ P.Ax ∧ d.axioms ⊆ A ∧ ∀ n ∈ d.refs, (M n).isSome
  -- 7. The interface is the cone of the exports, which are the module's own names: it
  -- holds the exports, and only declarations of the run in their cone.
  | .exportsIn => ∀ n ∈ inp.exports, (∃ d ∈ inp.user, n ∈ d.names) ∧ ∃ x ∈ inp.iface, n ∈ x.names
  | .ifaceCone => ∀ x ∈ inp.iface, InCone inp.pool inp.exports x
  -- 7. The cone is closed. A name an interface entry mentions is, if the run declares it,
  -- in the interface; otherwise an environment name. Cones follow statements and
  -- definition values, never proofs: proofs stay with their owner.
  | .coneClosed => ∀ x ∈ inp.iface, ∀ n ∈ x.refs,
      n ∈ inp.names → ∃ x' ∈ inp.iface, n ∈ x'.names
  | .coneEnv => ∀ x ∈ inp.iface, ∀ n ∈ x.refs,
      n ∉ inp.names → P.envDecl inp.env n ≠ none
  -- 8. Some kernel accepted every run of the tree.
  | .kernelsNonempty => (out P inp).kernels ≠ []
  -- 9. The approvals where the owner changes.
  | .depApprovals => ∀ d ∈ inp.deps, d.owner ≠ inp.owner → Msg.sig d.owner (approval .cite d) ⊏ w
  | .finalApproval => inp.isPublic = true → Msg.sig inp.owner (approval .publish (out P inp)) ⊏ w

/-- An image that runs the checks `run` (for Margin's image: all of them). On witness `w`
it commits `J` only if `J = out P inp` for an input `inp` that passes those checks. Any
other image commits any bytes. -/
def guestWith (P : Params σ) (Good : ℕ → Prop) (run : Check → Prop) : Guest where
  Run i w j := Plain j ∧ (Good i → ∃ J, j = .jr J ∧
    ∃ inp : Input σ, J = out P inp ∧ ∀ c, run c → c.holds P w inp)
  run_plain h := h.1

/-- **Assumption A5 (the guest is correct).** An image in `Good` (a build of Margin's
guest) runs every check. -/
def guest (P : Params σ) (Good : ℕ → Prop) : Guest := guestWith P Good fun _ ↦ True

/-- The checks the properties need. The others (`depsPrivate`, `depsUsed`, `exportsIn`,
`coneEnv`, `kernelsNonempty`) are not needed in the model: `Properties.lean` proves the
properties for an image that skips them. -/
abbrev Check.Needed (c : Check) : Prop :=
  c ∉ [Check.depsPrivate, .depsUsed, .exportsIn, .coneEnv, .kernelsNonempty]

/-! ## 7. What the verifier checks -/

/-- A verifier's configuration: Margin's list key; whether it uses the signed manifest
(not with `--recheck`); its pinned entries, which its operator recomputed (a rebuilt
image, a re-exported environment) and which it trusts without a signature; the lowest
list `sequence` it accepts; its kernel policy (allow-list clauses: a journal passes if,
for every clause, it lists at least one kernel of that clause; `[[a], [b]]` requires both
`a` and `b`, `[[a, b]]` either); the same over the checkers of the environment
(`env_require`); and the format version it checks the receipt against. -/
structure Policy where
  listKey : ℕ
  useManifest : Bool := true
  pinnedImages : List ImageEntry := []
  pinnedEnvs : List EnvEntry := []
  minSeq : ℕ
  require : List (List ℕ)
  envRequire : List (List ℕ)
  format : ℕ

/-- The image entries the verifier trusts: its pinned ones, then, if it uses the
manifest, the manifest's for the images it did not pin (a pinned entry replaces the
manifest's, so one image has one trusted entry). -/
def Policy.images (V : Policy) (L : TrustLists) : List ImageEntry :=
  V.pinnedImages ++
    if V.useManifest then L.checkers.filter (·.image ∉ V.pinnedImages.map (·.image)) else []

/-- The environment entries the verifier trusts, as `Policy.images`. -/
def Policy.envs (V : Policy) (L : TrustLists) : List EnvEntry :=
  V.pinnedEnvs ++
    if V.useManifest then L.envs.filter (·.root ∉ V.pinnedEnvs.map (·.root)) else []

/-- The checks of the verifier, in the order of `docs/protocol.md`, "Verification". -/
inductive VCheck where
  | configOK | listsOK | signed | recent | imageListed | isPublic | selfId | kernelsListed | policy | envListed
  | formats | allLeaves
  deriving DecidableEq

/-- What each check requires: trust lists `L`, signatures `sigs` on them, the receipt
`zk i (jr J)`, and the published leaves `shown`. -/
def VCheck.holds (P : Params σ) (V : Policy) (L : TrustLists) (sigs : Msg) (i : ℕ)
    (J : Journal) (shown : List (Entry σ)) : VCheck → Prop
  -- 1. The configuration is usable: a policy without empty clauses. 2. The manifest (if
  -- used) and the pinned entries each name each image and environment once.
  | .configOK => V.require ≠ [] ∧ (∀ c ∈ V.require, c ≠ []) ∧
      V.envRequire ≠ [] ∧ ∀ c ∈ V.envRequire, c ≠ []
  | .listsOK => (V.useManifest = true →
        (L.checkers.map (·.image)).Nodup ∧ (L.envs.map (·.root)).Nodup) ∧
      (V.pinnedImages.map (·.image)).Nodup ∧ (V.pinnedEnvs.map (·.root)).Nodup
  -- 3. If the verifier uses the manifest, Margin's list key signed it, and 4. it is
  -- recent enough. (5. `receiptOK` is A1: the receipt is the term `zk i (jr J)`.)
  | .signed => V.useManifest = true → Msg.sig V.listKey (.lists L) ⊏ sigs
  | .recent => V.useManifest = true → V.minSeq ≤ L.sequence
  -- 6. A trusted entry has image `i`, not revoked; no entry of `L` or pinned entry revokes
  -- `i` (`L` counts even unsigned: a revocation can only refuse). 7. `J` is public.
  -- 8. `J.self_id` is `i`.
  | .imageListed => (∃ c ∈ V.images L, c.image = i ∧ c.status ≠ .revoked) ∧
      ∀ c ∈ V.pinnedImages ++ L.checkers, c.image = i → c.status ≠ .revoked
  | .isPublic => J.isPublic = true
  | .selfId => J.self = i
  -- 9. A trusted entry lists every kernel of `J` for `i`. 10. The kernel policy.
  | .kernelsListed => ∀ k ∈ J.kernels, ∃ c ∈ V.images L, c.image = i ∧ c.status ≠ .revoked ∧
      k ∈ c.kernels
  | .policy => ∀ c ∈ V.require, ∃ k ∈ c, k ∈ J.kernels
  -- 11. A trusted entry has the environment, not revoked, checked by checkers that meet
  -- `env_require`; no entry revokes it (as in 6).
  | .envListed => (∃ e ∈ V.envs L, e.root = J.env ∧ e.status ≠ .revoked ∧
      ∀ c ∈ V.envRequire, ∃ k ∈ c, k ∈ e.checkedBy) ∧
      ∀ e ∈ V.pinnedEnvs ++ L.envs, e.root = J.env → e.status ≠ .revoked
  -- 12. The trusted entries of the image and of the environment are of the verifier's
  -- version.
  | .formats => (∀ c ∈ V.images L, c.image = i → c.format = V.format) ∧
      ∀ e ∈ V.envs L, e.root = J.env → e.format = V.format
  -- 13. These are all the leaves: the tree of the leaves, in order, has root `J.iface`.
  -- (The real tree is RFC 9162's over `J.iface_size` leaves sorted by name hash; its root
  -- is injective for a fixed count, `Formats.root_inj`.)
  | .allLeaves => P.H.root (Tree.ofList (shown.map .pub)) = J.iface

/-- The verifier accepts: every check holds. -/
def VAccepts (P : Params σ) (V : Policy) (L : TrustLists) (sigs : Msg) (i : ℕ) (J : Journal)
    (shown : List (Entry σ)) : Prop :=
  ∀ c : VCheck, c.holds P V L sigs i J shown

/-- The verifier checks the properties need. The others (`configOK`, `listsOK`, `recent`,
`kernelsListed`) are not needed: `Properties.lean` proves the properties for a verifier
that skips them. (`configOK` makes the policies meaningful. `listsOK` makes a revocation mean one thing to every verifier: with
an image listed twice, `accepted` and `revoked`, soundness still rests on A4.) -/
abbrev VCheck.Needed (c : VCheck) : Prop :=
  c ∉ [VCheck.configOK, .listsOK, .recent, .kernelsListed]

/-- **Assumption A4 (correct lists),** as a verifier of format version `f` relies on it:
every image listed for `f` and not revoked is a build of Margin's guest, and every
environment root listed for `f` and not revoked is a correct environment.

The model is the part of the protocol of one version: `P`, `Good` and `GoodEnv` are those
of version `f`. Entries of other versions are correct for their own version, which this
version's guest does not implement: A4 tells a verifier of `f` nothing about them, and
`formats` refuses them. -/
def ListOK (Good GoodEnv : ℕ → Prop) (f : ℕ) (L : TrustLists) : Prop :=
  (∀ c ∈ L.checkers, c.status ≠ .revoked → c.format = f → Good c.image) ∧
  ∀ e ∈ L.envs, e.status ≠ .revoked → e.format = f → GoodEnv e.root

/-- **Assumption A4 (trust lists),** for verifier configuration `V`: its pinned entries
are correct (its operator recomputed them); and, if it uses the manifest, Margin's list
key is not compromised and signs only correct lists. -/
def TrustedLists (KP : ℕ → Prop) (Ap : ℕ → Msg → Prop) (Good GoodEnv : ℕ → Prop)
    (V : Policy) : Prop :=
  ListOK Good GoodEnv V.format ⟨0, 0, V.pinnedImages, V.pinnedEnvs⟩ ∧
  (V.useManifest = true → ¬ KP V.listKey ∧
    ∀ L, Ap V.listKey (.lists L) → ListOK Good GoodEnv V.format L)

/-- A verifier strand of execution `B` received signatures `sigs` and the receipt
`zk i (jr J)`. -/
def Received (B : Bundle Strand) (sigs : Msg) (i : ℕ) (J : Journal) : Prop :=
  ∃ n0, (⟨(n0, [⊖ sigs, ⊖ .zk i (.jr J)]), 1⟩ : Node Strand) ∈ B

/-! ## 8. Kernels

What a statement says depends on what its names mean (A8). Then two assumptions about
kernels; the properties that need them take them as hypotheses. -/

/-- The meaning of `x` depends on name `n`, when names mean `M n`: `x` mentions `n`, or
mentions a name whose meaning depends on `n`. -/
inductive DependsOn (M : ℕ → Option (Entry σ)) (x : Entry σ) : ℕ → Prop
  | ref (n : ℕ) : n ∈ x.refs → DependsOn M x n
  | step (m n : ℕ) (y : Entry σ) : DependsOn M x m → M m = some y → n ∈ y.refs →
      DependsOn M x n

/-- What statements mean: whether entry `e` holds when names mean `M`. Any proposition:
the model does not fix a logic. -/
structure Semantics (σ : Syntax) where
  Holds : (ℕ → Option (Entry σ)) → Entry σ → Prop

/-- **Assumption A8 (meaning is local).** Whether an entry holds depends only on what the
names it reaches mean. (In Lean, a constant means what its declaration says, and the
declaration mentions only the names in its `refs`.) -/
def Semantics.Local (S : Semantics σ) : Prop :=
  ∀ M M' e, (∀ n, DependsOn M e n → M n = M' n) → S.Holds M e → S.Holds M' e

/-- How environment `e` reads names: as its declarations. -/
def envMeaning (P : Params σ) (e n : ℕ) : Option (Entry σ) := (P.envDecl e n).map meaning

/-- Entries in which no name is defined twice, and each entry mentions only names
defined before it, or its own (Lean's rule for adding declarations). -/
inductive WellScoped : List (Entry σ) → Prop
  | nil : WellScoped []
  | snoc (E : List (Entry σ)) (e : Entry σ) : WellScoped E → (names (E ++ [e])).Nodup →
      (∀ n ∈ e.refs, n ∈ e.names ∨ n ∈ names E) → WellScoped (E ++ [e])

/-- **Assumption A6 (kernels resolve names),** for the kernels in `Sound`. Given a
well-scoped context (K1, which the guest guarantees: kernels trust their context), a
sound kernel accepts a module only if the context followed by the module is well scoped:
it refuses unknown and duplicate names in the module. -/
def KernelsResolve (P : Params σ) (Sound : ℕ → Prop) : Prop :=
  ∀ k ctx user, Sound k → P.Accepts k ctx user → WellScoped ctx →
    WellScoped (ctx ++ user.map meaning)

/-- K3: reading `M` gives every built-in name it defines its standard declaration. -/
def BuiltinsStd (P : Params σ) (M : ℕ → Option (Entry σ)) : Prop :=
  ∀ n y, M n = some y → n ∈ P.builtinNames → ∃ b ∈ P.builtins, y = meaning b

/-- Reading `M` completes reading `K`: it reads every name `K` reads, as `K` does or with
the body `K` does not see (a statement-only opening, completed by its declaration). -/
def Completes (K M : ℕ → Option (Entry σ)) : Prop :=
  ∀ n y, K n = some y → M n = some y ∨ ∃ y', M n = some y' ∧ y = y'.stmtOnly

/-- **Assumption A7 (kernels are sound),** for the kernels in `Sound`. A kernel reads
names as the first declaration of that name in the context, then in the module; some
context entries may be statements only. Given a well-scoped context (K1), take any
reading `M` that completes the kernel's, in which built-in names are standard (K3) and
every context name with allowed axioms holds. If the module is safe and has no axioms
(K4), every
declaration a sound kernel accepts that records the axioms of what it mentions, all
allowed, holds in `M`. (K4 lets a kernel that accepts user axioms, such as nanoda in
Margin's configuration, be sound.)

Reading over every completion is A9: a statement-only opening says no more than the
declaration it comes from, so what is proved from the statement holds of any value that
satisfies it. With no statement-only openings, `M` is the kernel's own reading, or reads
more names. -/
def KernelsSound (P : Params σ) (S : Semantics σ) (Sound : ℕ → Prop) : Prop :=
  ∀ k ctx user, Sound k → P.Accepts k ctx user → WellScoped ctx →
    ∀ M, Completes (resolve (ctx ++ user.map meaning)) M → BuiltinsStd P M →
    (∀ y ∈ ctx, ∀ y', M y.name = some y' → y'.axioms ⊆ P.Ax → S.Holds M y') →
    (∀ d ∈ user, d.isAxiom = false) → (∀ d ∈ user, d.safe = true) → ∀ d ∈ user, axiomsOf (resolve (ctx ++ user.map meaning)) d ⊆ d.axioms → d.axioms ⊆ P.Ax →
      S.Holds M (meaning d)

/-- **Assumption A7, the verifier's part.** Some clause of the verifier's policy has only
sound kernels, so every journal it accepts lists a sound kernel. -/
def SoundPolicy (V : Policy) (Sound : ℕ → Prop) : Prop :=
  ∃ c ∈ V.require, ∀ k ∈ c, Sound k

/-- Correct environments are closed (part of A4): their declarations mention only their
own names. -/
def EnvsClosed (P : Params σ) (GoodEnv : ℕ → Prop) : Prop :=
  ∀ e n d, GoodEnv e → P.envDecl e n = some d → ∀ m ∈ (meaning d).refs, P.envDecl e m ≠ none

/-- What correct environments are (part of A4). -/
structure EnvsCorrect (P : Params σ) (S : Semantics σ) (GoodEnv : ℕ → Prop) : Prop where
  /-- Every safe declaration with allowed axioms holds, its names read as the
  environment's. (Every Lean environment has `sorryAx`, which states `False`; its axioms
  are not allowed. A declaration that is not safe may state anything.) -/
  holds : ∀ e n d, GoodEnv e → P.envDecl e n = some d → d.safe = true → d.axioms ⊆ P.Ax →
    S.Holds (envMeaning P e) (meaning d)
  /-- The allowed axioms are environment declarations. -/
  axioms : ∀ e n, GoodEnv e → n ∈ P.Ax → P.envDecl e n ≠ none
  /-- Built-in names are their standard declarations. -/
  builtins : ∀ e n d, GoodEnv e → P.envDecl e n = some d → n ∈ P.builtinNames →
    d ∈ P.builtins
  closed : EnvsClosed P GoodEnv

/-! ## 9. The conclusions -/

/-- A journal `j` is valid for image `i`: some witness `w` makes `i` commit it; every
signature in `w` by an uncompromised principal was approved by that principal; and every
receipt of image `i` in `w` is valid too. -/
inductive Valid (G : Guest) (KP : ℕ → Prop) (Ap : ℕ → Msg → Prop) (i : ℕ) : Msg → Prop
  | mk (w j : Msg) : G.Run i w j → (∀ a m, Msg.sig a m ⊏ w → ¬ KP a → Ap a m) →
      (∀ d, Msg.zk i d ⊏ w → Valid G KP Ap i d) → Valid G KP Ap i j

/-- The run with input `inp` and every run below it are good, for image `i`, environment
`e` and kernels `Ks`. `below d` is the input of the run that made dependency `d`.

* The run was made by image `i`, over environment `e`, and its environment declarations
  are `e`'s.
* Every kernel in `Ks` accepted its module; its declarations record the axioms of what
  they mention, all allowed, and none is an axiom. Its environment declarations and its
  module are safe.
* Every dependency of another owner was approved by that owner, if uncompromised.
* Its context is well scoped (K1), its openings are closed, its own names are neither
  environment names nor built-in names, and its interface is its declarations.
* Every dependency was made by a good run; every declaration the run opens is in the
  interface of each dependency it is opened from (so, by induction, it was checked in
  that run's tree). -/
inductive RunOK (P : Params σ) (i : ℕ) (KP : ℕ → Prop) (Ap : ℕ → Msg → Prop) (e : ℕ)
    (Ks : List ℕ) : Input σ → Prop
  | mk (inp : Input σ) (below : Journal → Input σ) :
      inp.self = i → inp.env = e → (∀ d ∈ inp.envOpened, ∀ n ∈ d.names, P.envDecl e n = some d) →
      (∀ k ∈ Ks, P.Accepts k inp.context inp.user) →
      (∀ d ∈ inp.user, axiomsOf (resolve (inp.context ++ inp.user.map meaning)) d ⊆ d.axioms ∧
        d.axioms ⊆ P.Ax) →
      (∀ d ∈ inp.deps, d.owner ≠ inp.owner → ¬ KP d.owner → Ap d.owner (approval .cite d)) →
      (∀ d ∈ inp.deps, d = out P (below d)) →
      WellScoped inp.context → inp.openedClosed →
      (∀ d ∈ inp.user, ∀ n ∈ d.names, P.envDecl e n = none) →
      (∀ d ∈ inp.user, ∀ n ∈ d.names, n ∉ P.builtinNames) → inp.iface ⊆ inp.pool →
      (∀ d ∈ inp.deps, RunOK P i KP Ap e Ks (below d)) →
      (∀ o ∈ inp.opened, o.sources ≠ [] ∧ ∀ s ∈ o.sources,
        s.dep ∈ inp.deps ∧ o.entry ∈ (below s.dep).iface) →
      (∀ d ∈ inp.envOpened, d.safe = true) → (∀ d ∈ inp.user, d.safe = true) →
      RunOK P i KP Ap e Ks inp

/-- Run `r` is in the tree of run `inp`: it is `inp`, or it is in the tree of a run that
committed one of `inp`'s dependencies. -/
inductive InTree (P : Params σ) : Input σ → Input σ → Prop
  | self (inp : Input σ) : InTree P inp inp
  | dep {inp r : Input σ} (r' : Input σ) : out P r' ∈ inp.deps → InTree P r' r → InTree P inp r

/-- Every module of another owner that journal `J` lists in `uses` was approved by that
owner, if uncompromised. -/
def UsesApproved (KP : ℕ → Prop) (Ap : ℕ → Msg → Prop) (J : Journal) : Prop :=
  ∀ u ∈ J.uses, ¬ KP u.2.2 → ∃ d : Journal, (d.iface, d.module, d.owner) = u ∧ Ap u.2.2 (approval .cite d)

/-- How the kernels of run `inp` resolve a name: in the context, then in the module. -/
def Input.kernelMeaning (inp : Input σ) : ℕ → Option (Entry σ) :=
  resolve (inp.context ++ inp.user.map meaning)

/-- How a reader resolves a name in a statement: as the environment's declaration if the
environment has one (a reader trusts the names of the library), otherwise as a published
leaf. -/
def readerMeaning (P : Params σ) (e : ℕ) (E : List (Entry σ)) (n : ℕ) : Option (Entry σ) :=
  match P.envDecl e n with
  | some d => some (meaning d)
  | none => resolve E n

/-- How run `inp` reads names in full: as the kernels do, but with the environment
declarations in full (the kernels may have seen only their statements); and names the
kernels do not see (those mentioned by bodies they did not see) as the environment's. -/
def Input.fullMeaning (P : Params σ) (inp : Input σ) (n : ℕ) : Option (Entry σ) :=
  match resolve (inp.envOpened.map meaning ++ inp.pool) n with
  | some y => some y
  | none => envMeaning P inp.env n

/-- The published entries `E` of the final run `inp` **mean what the kernels checked**:

* each entry is what the kernels had under each name it defines;
* each name an entry mentions means something to a reader: an environment declaration
  or another entry;
* each name an entry defines, and every name its meaning depends on, means the same to a
  reader as to the run, read in full. -/
structure SameMeaning (P : Params σ) (inp : Input σ) (E : List (Entry σ)) : Prop where
  checked : ∀ x ∈ E, ∀ n ∈ x.names, inp.kernelMeaning n = some x
  resolves : ∀ x ∈ E, ∀ n ∈ x.refs, readerMeaning P inp.env E n ≠ none
  read : ∀ x ∈ E, ∀ n, n ∈ x.names ∨ DependsOn (inp.fullMeaning P) x n →
    readerMeaning P inp.env E n = inp.fullMeaning P n

/-- What a verifier's acceptance of journal `J` of image `i`, with published leaves
`shown`, gives:

* the image is a build of Margin's guest, and the environment is correct;
* the owner approved `J`, and every module of another owner in `uses` was approved;
* every leaf's axioms are allowed;
* `J` lists at least one kernel of each clause of the policy;
* `J` was committed by a run with input `inp`, whose tree is good for every kernel `J`
  lists; every other owner of a run in its tree is in `uses`; the leaves are exactly its
  interface;
* if some clause of the policy has only kernels that resolve names (A6), and correct
  environments are closed, the leaves mean what the kernels checked. -/
structure Accepted (P : Params σ) (Good GoodEnv : ℕ → Prop) (KP : ℕ → Prop)
    (Ap : ℕ → Msg → Prop) (V : Policy) (i : ℕ) (J : Journal) (shown : List (Entry σ)) : Prop where
  good_image : Good i
  good_env : GoodEnv J.env
  owner_approved : ¬ KP J.owner → Ap J.owner (approval .publish J)
  uses_approved : UsesApproved KP Ap J
  leaves_axioms : ∀ x ∈ shown, x.axioms ⊆ P.Ax
  policy : ∀ c ∈ V.require, ∃ k ∈ c, k ∈ J.kernels
  final_run : ∃ inp, J = out P inp ∧ RunOK P i KP Ap J.env J.kernels inp ∧
    (∀ r, InTree P inp r → r.owner ≠ J.owner → ∃ u ∈ J.uses, u.2.2 = r.owner) ∧
    shown = inp.iface ∧
    (∀ Sound, SoundPolicy V Sound → KernelsResolve P Sound → EnvsClosed P GoodEnv →
      SameMeaning P inp shown)

end MarginModel
