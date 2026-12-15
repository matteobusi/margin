/-
# Margin's protocol: the model

This file is the whole model. It has every definition that the properties in
`Properties.lean` depend on, in reading order, and no proofs. To audit the model, read
this file, then `Properties.lean`. `Sanity.lean` shows the properties are not vacuous and
that each check is needed; `Proofs/` holds the proofs and needs no reading.

Contents:

1. Data: declarations and what they mean, interface entries, journals, trust lists.
2. Interface trees and their hash (assumption A2).
3. Messages; the receipt `zk i j` (assumption A1).
4. Guests: what an image may commit.
5. Roles: the attacker, signers, provers, verifiers (assumption A3); executions.
6. What Margin's image checks, one check at a time (assumption A5).
7. What the verifier checks, one check at a time; correct trust lists (assumption A4).
8. What statements mean (A8); kernels: how they resolve names (A6), when they are sound
   (A7).
9. The conclusions: good trees of runs, true theorems, statements that mean what was
   checked.

**How the pieces connect.** Sections 3–5 are the strand space: who can send what. A receipt
`zk i j` can only be made by `prove` or by an honest prover, and both need `G.Run i w j`
for the guest `G` of the execution. The properties take `G` to be `guest P Good` (section
6): an image in `Good` commits only what its checks allow. The verifier is a strand that
receives a receipt; what it checks (`VAccepts`, section 7) is a hypothesis of the
properties about what it received. Sections 8–9 name what the properties conclude.

Where `docs/protocol.md` and this file differ, this file is what is proved.
-/
import StrandsLean.Common.EmbeddedTraceStrands
import StrandsLean.Common.Bundles
import Mathlib.Logic.Function.Basic

namespace MarginModel

open StrandsLean

/-! ## 1. Data

Principals, images, kernels, names and hash values are natural numbers. Statements have
structure, so that what a statement says depends on what its names mean. -/

/-- A term: a number, a name (the value of the declaration of that name), or a sum. -/
inductive Term where
  | num : ℕ → Term
  | const : ℕ → Term
  | add : Term → Term → Term
  deriving DecidableEq, Repr

/-- A statement: `ℕ` (the type of a definition) or an equation (what a theorem states).
`False` is `0 = 1`. -/
inductive Stmt where
  | nat : Stmt
  | eq : Term → Term → Stmt
  deriving DecidableEq, Repr

/-- The names a term mentions. -/
def Term.consts : Term → List ℕ
  | .num _ => []
  | .const n => [n]
  | .add a b => a.consts ++ b.consts

/-- The names a statement mentions. -/
def Stmt.consts : Stmt → List ℕ
  | .nat => []
  | .eq a b => a.consts ++ b.consts

/-- `False`. -/
def falseStmt : Stmt := .eq (.num 0) (.num 1)

/-- A declaration: its name, its statement (type), its body (value, or proof of a
theorem), whether it is a theorem, and its recorded axioms. -/
structure Decl where
  name : ℕ
  stmt : Stmt
  body : Term
  isThm : Bool
  axioms : List ℕ
  deriving DecidableEq, Repr

/-- The names a declaration's statement mentions. -/
def Decl.typeRefs (d : Decl) : List ℕ := d.stmt.consts
/-- The names a declaration's body mentions. -/
def Decl.valueRefs (d : Decl) : List ℕ := d.body.consts

/-- What a declaration means, as an interface entry shows it: name, statement, axioms,
the body if it is part of the meaning, and the names the meaning mentions. -/
structure Entry where
  name : ℕ
  stmt : Stmt
  body : Option Term
  isThm : Bool
  axioms : List ℕ
  refs : List ℕ
  deriving DecidableEq, Repr

/-- The meaning of `d` to someone who has its body (`full`) or only its statement. A
theorem means its statement: any proof will do. A definition means its statement and its
body; without the body it is an unknown constant of that type. -/
def meaning (full : Bool) (d : Decl) : Entry :=
  let withBody := full && !d.isThm
  { name := d.name
    stmt := d.stmt
    body := if withBody then some d.body else none
    isThm := d.isThm
    axioms := d.axioms
    refs := if withBody then d.typeRefs ++ d.valueRefs else d.typeRefs }

/-- A journal, version 4, without `version` and `note` (they play no role here).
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

/-- Trust lists (`checkers.json` and `envs.json` together): a sequence number, the
accepted images with the kernels each contains, and the accepted environment roots. -/
structure TrustLists where
  sequence : ℕ
  checkers : List (ℕ × List ℕ)
  envs : List ℕ
  deriving DecidableEq, Repr

/-! ## 2. Interface trees and their hash -/

/-- A leaf of an interface tree: a public entry (final run); a full declaration and the
names it mentions that are the environment's (module run); or the salt of a private
interface. -/
inductive Leaf where
  | pub : Entry → Leaf
  | priv : Decl → List ℕ → Leaf
  | salt : ℕ → Leaf
  deriving DecidableEq

/-- The shape of an interface tree. -/
inductive Tree where
  | empty : Tree
  | leaf : Leaf → Tree
  | node : Tree → Tree → Tree

/-- The leaves of a tree, left to right. -/
def Tree.leaves : Tree → List Leaf
  | .empty => []
  | .leaf l => [l]
  | .node l r => l.leaves ++ r.leaves

/-- A tree with the given leaves. (The real tree is balanced; only the leaves matter
here.) -/
def Tree.ofList : List Leaf → Tree
  | [] => .empty
  | l :: ls => .node (.leaf l) (Tree.ofList ls)

/-- **Assumption A2.** The hash of interface trees, with domain separation: leaf hashes are
injective (a public entry, a private entry and a salt never hash alike), node hashes are
injective, and hashes of different kinds never coincide. -/
structure HashFn where
  leaf : Leaf → ℕ
  node : ℕ → ℕ → ℕ
  empty : ℕ
  leaf_inj : Function.Injective leaf
  node_inj : ∀ {a b c d}, node a b = node c d → a = c ∧ b = d
  leaf_ne_node : ∀ l a b, leaf l ≠ node a b
  empty_ne_node : ∀ a b, empty ≠ node a b
  empty_ne_leaf : ∀ l, empty ≠ leaf l

/-- The root of a tree. -/
def HashFn.root (H : HashFn) : Tree → ℕ
  | .empty => H.empty
  | .leaf l => H.leaf l
  | .node l r => H.node (H.root l) (H.root r)

/-- An audit path, from the root down: `(true, s)` means "we are the right child and `s`
is the hash of the left sibling". -/
abbrev Path := List (Bool × ℕ)

/-- The root recomputed from a leaf hash and an audit path. -/
def HashFn.climb (H : HashFn) : Path → ℕ → ℕ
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
  | .τ | .data _ | .jr _ | .lists _ | .sec _ | .priv _ => inferInstanceAs (Decidable (a = _))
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
  /-- Read the message of a signature, the journal of a receipt. -/
  | unsign (a : ℕ) (m : Msg) (i : ℕ) : Pen G KP (i, [⊖ .sig a m, ⊕ m])
  | journal (img : ℕ) (j : Msg) (i : ℕ) : Pen G KP (i, [⊖ .zk img j, ⊕ j])
  /-- Prove: run any image on a witness it has, and make the receipt. -/
  | prove (img : ℕ) (w j : Msg) (i : ℕ) : G.Run img w j → Pen G KP (i, [⊖ w, ⊕ .zk img j])

/-- The honest roles. `Ap a m`: principal `a` decides to sign `m` (an owner approves a
journal; a list signer signs trust lists).

* `approve`: a signer signs only what it decides to.
* `prover`: the witness is `pair r x`. `r` (the dependency receipts and approvals it was
  sent) comes from the network; `x` (its proofs, and approvals given to it directly) stays
  private. It holds only genuine approvals, and no receipts, in `x`.
* `verifier`: receives signed trust lists and a receipt. What it checks is `VAccepts`
  (section 7). -/
inductive Honest (G : Guest) (Ap : ℕ → Msg → Prop) : Strand → Prop
  | approve (a : ℕ) (m : Msg) (i : ℕ) : Ap a m → Honest G Ap (i, [⊖ m, ⊕ .sig a m])
  | prover (img : ℕ) (r x j : Msg) (i : ℕ) :
      G.Run img (.pair r x) j →
      (∀ a m, Msg.sig a m ⊏ x → Ap a m) →
      (∀ i' d, ¬ Msg.zk i' d ⊏ x) →
      Honest G Ap (i, [⊖ r, ⊕ .zk img j])
  | verifier (sigs : Msg) (img : ℕ) (j : Msg) (i : ℕ) :
      Honest G Ap (i, [⊖ sigs, ⊖ .zk img j])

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
* `AxOK d`: no forbidden constant in `d`, and its axioms follow the policy.
* `envDecl e n`: the declaration named `n` in the environment with root `e`, if any.
* `H`: the hash of interface trees (A2). -/
structure Params where
  Accepts : ℕ → List Entry → List Decl → Prop
  AxOK : Decl → Prop
  envDecl : ℕ → ℕ → Option Decl
  H : HashFn

/-- A declaration of a dependency, opened in a run: the dependency's journal, the
declaration, whether it is opened in full, which of the names it mentions are the
environment's (in the dependency's run), and its audit path in the dependency's
interface. -/
structure Opening where
  dep : Journal
  decl : Decl
  full : Bool
  fromEnv : List ℕ
  path : Path

/-- The private input of a run. -/
structure Input where
  /-- `self_id`: the image required of the dependencies. The guest cannot know its own
  image ID; the verifier checks this field instead. -/
  self : ℕ
  env : ℕ
  /-- The environment declarations given to the kernels. -/
  envOpened : List Decl
  deps : List Journal
  opened : List Opening
  /-- The module's own declarations, in order. -/
  user : List Decl
  kernels : List ℕ
  exports : List ℕ
  /-- The interface: the exports and their cone, each with whether the run has its
  body. -/
  iface : List (Decl × Bool)
  owner : ℕ
  module : ℕ
  isPublic : Bool
  salt : ℕ

/-- The declarations of a run, each with whether the run has its body: the opened ones,
then the module's own. -/
def Input.pool (inp : Input) : List (Decl × Bool) :=
  inp.opened.map (fun o ↦ (o.decl, o.full)) ++ inp.user.map (·, true)

/-- The names of the run's declarations. -/
def Input.names (inp : Input) : List ℕ := inp.pool.map (·.1.name)

/-- The names declaration `d` mentions that are not the run's: in a run that passes its
checks, those are the environment's. -/
def Input.envRefs (inp : Input) (d : Decl) : List ℕ :=
  (meaning true d).refs.filter (· ∉ inp.names)

/-- What the kernels are given before the module: the environment declarations, then the
opened ones, each as what it means to the run. -/
def Input.context (inp : Input) : List Entry :=
  inp.envOpened.map (meaning true) ++ inp.opened.map (fun o ↦ meaning o.full o.decl)

/-- The interface tree: public entries in a final run; full declarations and the salt in a
module run. -/
def ifaceTree (inp : Input) : Tree :=
  if inp.isPublic then Tree.ofList (inp.iface.map fun p ↦ .pub (meaning p.2 p.1))
  else .node (.leaf (.salt inp.salt))
    (Tree.ofList (inp.iface.map fun p ↦ .priv p.1 (inp.envRefs p.1)))

/-- What dependency `d` adds to the `uses` of a run of `owner`: `d` itself and what `d`
uses, except the modules of `owner`. -/
def usesOf (owner : ℕ) (d : Journal) : List (ℕ × ℕ × ℕ) :=
  ((d.iface, d.module, d.owner) :: d.uses).filter (·.2.2 != owner)

/-- The journal a run commits (steps 6 and 8). `kernels` is the chosen kernels intersected
with those of every dependency; `uses` has no duplicates. -/
def out (P : Params) (inp : Input) : Journal where
  self := inp.self
  kernels := inp.kernels.filter fun k ↦ inp.deps.all fun d ↦ decide (k ∈ d.kernels)
  env := inp.env
  owner := inp.owner
  uses := (inp.deps.flatMap (usesOf inp.owner)).dedup
  module := inp.module
  isPublic := inp.isPublic
  iface := P.H.root (ifaceTree inp)
  size := inp.iface.length

/-- Definitions are opened in full. (A definition opened as a statement would be an unknown
constant to the kernels.) -/
def Input.openedDefsFull (inp : Input) : Prop :=
  ∀ o ∈ inp.opened, o.decl.isThm = false → o.full = true

/-- **Openings are closed, each within its dependency.** Every name an opened declaration
mentions is opened too: from the environment if the dependency's run read it there,
otherwise from the same dependency. So every name means here what it meant in the run
that checked the declaration. -/
def Input.openedClosed (inp : Input) : Prop :=
  ∀ o ∈ inp.opened, ∀ n ∈ (meaning true o.decl).refs,
    (n ∈ o.fromEnv → n ∈ inp.envOpened.map (·.name)) ∧
    (n ∉ o.fromEnv → ∃ o' ∈ inp.opened, o'.dep = o.dep ∧ o'.decl.name = n)

/-- The checks of a run, in the order of `docs/protocol.md`, "Run". -/
inductive Check where
  | envOpened | depsSameImage | depsSameEnv | depsPrivate | depReceipts | openedOnRoot
  | openedDefsFull | openedClosed | kernelsAccept | axiomsOK | exportsIn | ifaceInPool
  | coneClosed | coneEnv | defsInFull
  | noShadowing | namesUnique | kernelsNonempty | depApprovals | finalApproval
  deriving DecidableEq

/-- What each check requires of input `inp`, on witness `w`. -/
def Check.holds (P : Params) (w : Msg) (inp : Input) : Check → Prop
  -- Step 1: the environment declarations are the environment's (openings on `env_root`).
  | .envOpened => ∀ d ∈ inp.envOpened, P.envDecl inp.env d.name = some d
  -- Step 2: each dependency was made by image `self`, over the same environment, and is
  -- private; its receipt is in the witness; each opened declaration is on its root.
  | .depsSameImage => ∀ d ∈ inp.deps, d.self = inp.self
  | .depsSameEnv => ∀ d ∈ inp.deps, d.env = inp.env
  | .depsPrivate => ∀ d ∈ inp.deps, d.isPublic = false
  | .depReceipts => ∀ d ∈ inp.deps, Msg.zk inp.self (.jr d) ⊏ w
  | .openedOnRoot => ∀ o ∈ inp.opened,
      o.dep ∈ inp.deps ∧ P.H.climb o.path (P.H.leaf (.priv o.decl o.fromEnv)) = o.dep.iface
  -- Step 2: definitions are opened in full; openings are closed.
  | .openedDefsFull => inp.openedDefsFull
  | .openedClosed => inp.openedClosed
  -- Step 3: each chosen kernel accepts the module, after the context.
  | .kernelsAccept => ∀ k ∈ inp.kernels, P.Accepts k inp.context inp.user
  -- Step 4: no forbidden constants; axiom policy.
  | .axiomsOK => ∀ d ∈ inp.user, P.AxOK d
  -- Step 5: the interface holds the exports, and only declarations of the run.
  | .exportsIn => ∀ n ∈ inp.exports, ∃ p ∈ inp.iface, p.1.name = n
  | .ifaceInPool => inp.iface ⊆ inp.pool
  -- Step 5: the cone is closed. A name an interface entry mentions is, if the run
  -- declares it, in the interface; otherwise an environment name.
  | .coneClosed => ∀ p ∈ inp.iface, ∀ n ∈ (meaning p.2 p.1).refs,
      n ∈ inp.names → ∃ q ∈ inp.iface, q.1.name = n
  | .coneEnv => ∀ p ∈ inp.iface, ∀ n ∈ (meaning p.2 p.1).refs,
      n ∉ inp.names → P.envDecl inp.env n ≠ none
  -- Step 5: definitions in the interface come with their body.
  | .defsInFull => ∀ p ∈ inp.iface, p.1.isThm = false → p.2 = true
  -- Step 5, final run: no interface name is an environment name (absence proofs).
  | .noShadowing => inp.isPublic = true → ∀ p ∈ inp.iface, P.envDecl inp.env p.1.name = none
  -- No name is declared twice in the run.
  | .namesUnique => inp.names.Nodup
  -- Step 6: some kernel accepted every run of the tree.
  | .kernelsNonempty => (out P inp).kernels ≠ []
  -- Step 7: the approvals where the owner changes.
  | .depApprovals => ∀ d ∈ inp.deps, d.owner ≠ inp.owner → Msg.sig d.owner (.jr d) ⊏ w
  | .finalApproval => inp.isPublic = true → Msg.sig inp.owner (.jr (out P inp)) ⊏ w

/-- An image that runs the checks `run` (for Margin's image: all of them). On witness `w`
it commits `J` only if `J = out P inp` for an input `inp` that passes those checks. Any
other image commits any bytes. -/
def guestWith (P : Params) (Good : ℕ → Prop) (run : Check → Prop) : Guest where
  Run i w j := Plain j ∧ (Good i → ∃ J, j = .jr J ∧
    ∃ inp : Input, J = out P inp ∧ ∀ c, run c → c.holds P w inp)
  run_plain h := h.1

/-- **Assumption A5 (the guest is correct).** An image in `Good` (a build of Margin's
guest) runs every check. -/
def guest (P : Params) (Good : ℕ → Prop) : Guest := guestWith P Good fun _ ↦ True

/-- The checks the properties need. The others (`depsPrivate`, `exportsIn`, `coneEnv`,
`defsInFull`, `namesUnique`) are not needed: `Properties.lean` proves the properties for
an image that skips them. -/
abbrev Check.Needed (c : Check) : Prop :=
  c ∉ [Check.depsPrivate, .exportsIn, .coneEnv, .defsInFull, .namesUnique]

/-! ## 7. What the verifier checks -/

/-- A verifier's configuration: the list signers it trusts and the threshold `k` of
`k`-of-`n`, the lowest list `sequence` it accepts, and its kernel policy (allow-list
clauses: a journal passes if, for every clause, it lists at least one kernel of that
clause; `[[a], [b]]` requires both `a` and `b`, `[[a, b]]` either). -/
structure Policy where
  signers : List ℕ
  threshold : ℕ
  minSeq : ℕ
  require : List (List ℕ)

/-- A published leaf, with its audit path. -/
abbrev Shown := Entry × Path

/-- The checks of the verifier, in the order of `docs/protocol.md`, "Verification". -/
inductive VCheck where
  | signed | recent | imageListed | isPublic | selfId | kernelsListed | policy | envListed
  | allLeaves | distinct | onRoot
  deriving DecidableEq

/-- What each check requires: trust lists `L`, signatures `sigs` on them, the receipt
`zk i (jr J)`, and the published leaves `shown`. -/
def VCheck.holds (P : Params) (V : Policy) (L : TrustLists) (sigs : Msg) (i : ℕ)
    (J : Journal) (shown : List Shown) : VCheck → Prop
  -- At least `threshold` distinct trusted signers signed `L`; `L` is recent enough.
  | .signed => ∃ S : List ℕ, S.Nodup ∧ V.threshold ≤ S.length ∧ S ⊆ V.signers ∧
      ∀ s ∈ S, Msg.sig s (.lists L) ⊏ sigs
  | .recent => V.minSeq ≤ L.sequence
  -- 1. `L` lists image `i`. 2. `J` is public. 3. `J.self_id` is `i`.
  | .imageListed => ∃ ks, (i, ks) ∈ L.checkers
  | .isPublic => J.isPublic = true
  | .selfId => J.self = i
  -- 4. `L` lists every kernel of `J` for `i`. 5. The kernel policy.
  | .kernelsListed => ∀ k ∈ J.kernels, ∃ ks, (i, ks) ∈ L.checkers ∧ k ∈ ks
  | .policy => ∀ c ∈ V.require, ∃ k ∈ c, k ∈ J.kernels
  -- 6. `L` lists the environment.
  | .envListed => J.env ∈ L.envs
  -- 7. These are all the leaves: as many as `J.size`, with distinct names, on the root.
  | .allLeaves => shown.length = J.size
  | .distinct => (shown.map (·.1.name)).Nodup
  | .onRoot => ∀ e ∈ shown, P.H.climb e.2 (P.H.leaf (.pub e.1)) = J.iface

/-- The verifier accepts: every check holds. -/
def VAccepts (P : Params) (V : Policy) (L : TrustLists) (sigs : Msg) (i : ℕ) (J : Journal)
    (shown : List Shown) : Prop :=
  ∀ c : VCheck, c.holds P V L sigs i J shown

/-- The verifier checks the properties need. The others (`recent`, `kernelsListed`) are
not needed: `Properties.lean` proves the properties for a verifier that skips them. -/
abbrev VCheck.Needed (c : VCheck) : Prop := c ∉ [VCheck.recent, .kernelsListed]

/-- **Assumption A4 (correct lists).** What honest list signers sign: every listed image
is a build of Margin's guest, and every listed root is a correct environment. -/
def ListOK (Good GoodEnv : ℕ → Prop) (L : TrustLists) : Prop :=
  (∀ c ∈ L.checkers, Good c.1) ∧ ∀ e ∈ L.envs, GoodEnv e

/-! ## 8. Kernels

What a statement says depends on what its names mean (A8). Then two assumptions about
kernels; the properties that need them take them as hypotheses. -/

/-- An entry mentions every name of its statement and of its body. -/
def Entry.WF (e : Entry) : Prop :=
  e.stmt.consts ⊆ e.refs ∧ ∀ b, e.body = some b → b.consts ⊆ e.refs

/-- The meaning of `x` depends on name `n`, when names mean `M n`: `x` mentions `n`, or
mentions a name whose meaning depends on `n`. -/
inductive DependsOn (M : ℕ → Option Entry) (x : Entry) : ℕ → Prop
  | ref (n : ℕ) : n ∈ x.refs → DependsOn M x n
  | step (m n : ℕ) (y : Entry) : DependsOn M x m → M m = some y → n ∈ y.refs →
      DependsOn M x n

/-- What statements mean: whether entry `e` holds when names mean `M`. Any proposition:
the model does not fix a logic. `Term` and `Stmt` are syntax, read by the protocol only
for the names they mention. -/
structure Semantics where
  Holds : (ℕ → Option Entry) → Entry → Prop

/-- **Assumption A8 (meaning is local).** Whether an entry holds depends only on what the
names it reaches mean. (In Lean, a constant means what its declaration says, and the
declaration mentions only the names in its `refs`.) -/
def Semantics.Local (S : Semantics) : Prop :=
  ∀ M M' e, Entry.WF e → (∀ n y, M n = some y → Entry.WF y) →
    (∀ n, DependsOn M e n → M n = M' n) → S.Holds M e → S.Holds M' e

/-- How a list of entries reads names: a name means the first entry of that name. -/
def resolve (E : List Entry) (n : ℕ) : Option Entry := E.find? (·.name == n)

/-- How environment `e` reads names: as its declarations. -/
def envMeaning (P : Params) (e n : ℕ) : Option Entry := (P.envDecl e n).map (meaning true)

/-- The names of a list of entries. -/
def names (E : List Entry) : List ℕ := E.map (·.name)

/-- Entries in which no name is declared twice, and each entry mentions only names
declared before it, or its own (Lean's rule for adding declarations). -/
inductive WellScoped : List Entry → Prop
  | nil : WellScoped []
  | snoc (E : List Entry) (e : Entry) : WellScoped E → e.name ∉ names E →
      (∀ n ∈ e.refs, n = e.name ∨ n ∈ names E) → WellScoped (E ++ [e])

/-- **Assumption A6 (kernels resolve names).** A kernel accepts a module only if the
context followed by the module is well scoped: it refuses unknown and duplicate names.
(Lean's kernels do; Margin's adapters must give them every declaration they use, the
environment's included, and not insert any unchecked.) -/
def KernelsResolve (P : Params) : Prop :=
  ∀ k ctx user, P.Accepts k ctx user → WellScoped (ctx ++ user.map (meaning true))

/-- **Assumption A7 (kernels are sound).** Read names as a kernel does (the first
declaration of that name in the context, then in the module). If every declaration of
the context holds, so does every accepted declaration that passes the axiom policy. -/
def KernelsSound (P : Params) (S : Semantics) : Prop :=
  ∀ k ctx user, P.Accepts k ctx user →
    (∀ y ∈ ctx, S.Holds (resolve (ctx ++ user.map (meaning true))) y) →
    ∀ d ∈ user, P.AxOK d → S.Holds (resolve (ctx ++ user.map (meaning true))) (meaning true d)

/-- Correct environments state only true things, their names read as the environment's. -/
def EnvsTrue (P : Params) (S : Semantics) (GoodEnv : ℕ → Prop) : Prop :=
  ∀ e n d, GoodEnv e → P.envDecl e n = some d → S.Holds (envMeaning P e) (meaning true d)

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
* Every kernel in `Ks` accepted its module, and its declarations pass the axiom policy.
* Every dependency of another owner was approved by that owner, if uncompromised.
* Its openings are closed, definitions in full, and its interface is its declarations.
* Every dependency was made by a good run; every declaration the run opens is in the
  interface of a dependency, with the names that dependency's run read in the
  environment (so, by induction, it was checked in that run's tree). -/
inductive RunOK (P : Params) (i : ℕ) (KP : ℕ → Prop) (Ap : ℕ → Msg → Prop) (e : ℕ)
    (Ks : List ℕ) : Input → Prop
  | mk (inp : Input) (below : Journal → Input) :
      inp.self = i → inp.env = e → (∀ d ∈ inp.envOpened, P.envDecl e d.name = some d) →
      (∀ k ∈ Ks, P.Accepts k inp.context inp.user) → (∀ d ∈ inp.user, P.AxOK d) →
      (∀ d ∈ inp.deps, d.owner ≠ inp.owner → ¬ KP d.owner → Ap d.owner (.jr d)) →
      (∀ d ∈ inp.deps, d = out P (below d)) →
      inp.openedClosed → inp.openedDefsFull → inp.iface ⊆ inp.pool →
      (∀ d ∈ inp.deps, RunOK P i KP Ap e Ks (below d)) →
      (∀ o ∈ inp.opened, o.dep ∈ inp.deps ∧ (∃ f, (o.decl, f) ∈ (below o.dep).iface) ∧
        o.fromEnv = (below o.dep).envRefs o.decl) →
      RunOK P i KP Ap e Ks inp

/-- Every module of another owner that journal `J` lists in `uses` was approved by that
owner, if uncompromised. -/
def UsesApproved (KP : ℕ → Prop) (Ap : ℕ → Msg → Prop) (J : Journal) : Prop :=
  ∀ u ∈ J.uses, ¬ KP u.2.2 → ∃ d : Journal, (d.iface, d.module, d.owner) = u ∧ Ap u.2.2 (.jr d)

/-- How the kernels of run `inp` resolve a name: in the context, then in the module. -/
def Input.kernelMeaning (inp : Input) : ℕ → Option Entry :=
  resolve (inp.context ++ inp.user.map (meaning true))

/-- How a reader resolves a name in a statement: as the environment's declaration if the
environment has one (a reader trusts the names of the library), otherwise as a published
leaf. -/
def readerMeaning (P : Params) (e : ℕ) (E : List Entry) (n : ℕ) : Option Entry :=
  match P.envDecl e n with
  | some d => some (meaning true d)
  | none => E.find? (·.name == n)

/-- The published entries `E` of the final run `inp` **mean what the kernels checked**:

* each entry is what the kernels had under its name;
* each entry's name, and every name its meaning depends on, means the same to a reader
  as to the kernels;
* every definition is shown with its body. -/
structure SameMeaning (P : Params) (inp : Input) (E : List Entry) : Prop where
  checked : ∀ x ∈ E, inp.kernelMeaning x.name = some x
  read : ∀ x ∈ E, ∀ n, n = x.name ∨ DependsOn inp.kernelMeaning x n →
    readerMeaning P inp.env E n = inp.kernelMeaning n
  defsShown : ∀ x ∈ E, x.isThm = false → x.body ≠ none

/-- What a verifier's acceptance of journal `J` of image `i`, with published leaves
`shown`, gives:

* the image is a build of Margin's guest, and the environment is correct;
* the owner approved `J`, and every module of another owner in `uses` was approved;
* `J` lists at least one kernel of each clause of the policy, and at least one kernel;
* `J` was committed by a run with input `inp`, whose tree is good for every kernel `J`
  lists; the leaves are exactly the entries of its interface, whose declarations are the
  run's own or opened from its dependencies;
* if kernels resolve names (A6), the leaves mean what the kernels checked. -/
structure Accepted (P : Params) (Good GoodEnv : ℕ → Prop) (KP : ℕ → Prop)
    (Ap : ℕ → Msg → Prop) (V : Policy) (i : ℕ) (J : Journal) (shown : List Shown) : Prop where
  good_image : Good i
  good_env : GoodEnv J.env
  owner_approved : ¬ KP J.owner → Ap J.owner (.jr J)
  uses_approved : UsesApproved KP Ap J
  policy : ∀ c ∈ V.require, ∃ k ∈ c, k ∈ J.kernels
  kernels_nonempty : J.kernels ≠ []
  final_run : ∃ inp, J = out P inp ∧ RunOK P i KP Ap J.env J.kernels inp ∧
    (∀ e ∈ shown, ∃ q ∈ inp.iface, e.1 = meaning q.2 q.1) ∧
    (∀ q ∈ inp.iface, ∃ e ∈ shown, e.1 = meaning q.2 q.1) ∧
    inp.iface ⊆ inp.pool ∧
    (KernelsResolve P → SameMeaning P inp (shown.map (·.1)))

end MarginModel
