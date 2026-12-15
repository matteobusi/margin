/-
# Margin's protocol: the model

This file is the whole model. It has every definition that the properties in
`Properties.lean` depend on, in reading order, and no proofs. To audit the model, read
this file, then `Properties.lean`. `Sanity.lean` shows the properties are not vacuous;
`Proofs/` holds the proofs and needs no reading.

Contents:

1. Data: declarations, interface entries, journals, trust lists.
2. Interface trees and their hash (assumption A2).
3. Messages; the receipt `zk i j` (assumption A1).
4. Guests: what an image may commit.
5. Roles: the attacker, signers, provers, verifiers (assumption A3); executions.
6. What Margin's image checks: steps 1–8 of `docs/protocol.md` (assumption A5).
7. What the verifier checks; correct trust lists (assumption A4).
8. The conclusions: valid receipts, good trees, and leaves that fix the meaning of the
   statements.

Where `docs/protocol.md` and this file differ, this file is what is proved.

Not modelled: kernel soundness ("K accepts" is abstract), the absence-proof check against
the sorted environment tree (the guest's check is modelled by its result), leaf origins,
`note`, `env_require`, expiry of lists.
-/
import StrandsLean.Common.EmbeddedTraceStrands
import StrandsLean.Common.Bundles
import Mathlib.Logic.Function.Basic

namespace MarginModel

open StrandsLean

/-! ## 1. Data

Principals, images, kernels, names, statements and hash values are natural numbers. -/

/-- A declaration: its name, its statement (type), its body (value or proof), whether it
is a theorem, its recorded axioms, and the names it mentions in its statement
(`typeRefs`) and in its body (`valueRefs`). -/
structure Decl where
  name : ℕ
  stmt : ℕ
  body : ℕ
  isThm : Bool
  axioms : List ℕ
  typeRefs : List ℕ
  valueRefs : List ℕ
  deriving DecidableEq, Repr

/-- An interface entry: what is committed, and later shown, of a declaration.
`body = none`: the proof is left out; `refs`: the names that what is shown mentions. -/
structure Entry where
  name : ℕ
  stmt : ℕ
  body : Option ℕ
  isThm : Bool
  axioms : List ℕ
  refs : List ℕ
  deriving DecidableEq, Repr

/-- The names a declaration's meaning depends on: for a theorem, its statement only (any
proof of it will do); for a definition, its statement and its body. -/
def coneRefs (d : Decl) : List ℕ :=
  if d.isThm then d.typeRefs else d.typeRefs ++ d.valueRefs

/-- The entry of declaration `d`. A private interface (`pub = false`, a module run)
commits to the full declaration; a public one (a final run) leaves out the proofs of
theorems. -/
def entryOf (pub : Bool) (d : Decl) : Entry where
  name := d.name
  stmt := d.stmt
  body := if pub && d.isThm then none else some d.body
  isThm := d.isThm
  axioms := d.axioms
  refs := if pub then coneRefs d else d.typeRefs ++ d.valueRefs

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

/-- The shape of an interface tree. `salt` is the extra leaf of a private interface. -/
inductive Tree where
  | empty : Tree
  | leaf : Entry → Tree
  | salt : ℕ → Tree
  | node : Tree → Tree → Tree

/-- The entries of a tree, left to right. -/
def Tree.leaves : Tree → List Entry
  | .empty | .salt _ => []
  | .leaf e => [e]
  | .node l r => l.leaves ++ r.leaves

/-- A tree with the given entries. (The real tree is balanced; only the set of entries
matters here.) -/
def Tree.ofList : List Entry → Tree
  | [] => .empty
  | e :: es => .node (.leaf e) (Tree.ofList es)

/-- **Assumption A2.** The hash of interface trees, with domain separation (the `0x00`,
`0x01` and `0x02` prefixes): each kind of hash is injective, and hashes of different kinds
never coincide. -/
structure HashFn where
  leaf : Entry → ℕ
  node : ℕ → ℕ → ℕ
  salt : ℕ → ℕ
  empty : ℕ
  leaf_inj : Function.Injective leaf
  node_inj : ∀ {a b c d}, node a b = node c d → a = c ∧ b = d
  leaf_ne_node : ∀ e a b, leaf e ≠ node a b
  salt_ne_node : ∀ s a b, salt s ≠ node a b
  salt_ne_leaf : ∀ s e, salt s ≠ leaf e
  empty_ne_node : ∀ a b, empty ≠ node a b
  empty_ne_leaf : ∀ e, empty ≠ leaf e

/-- The root of a tree. -/
def HashFn.root (H : HashFn) : Tree → ℕ
  | .empty => H.empty
  | .leaf e => H.leaf e
  | .salt s => H.salt s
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

* `Accepts k e opened user`: kernel `k` accepts the declarations `user`, over the
  environment with root `e` and the dependency declarations `opened` (each with `true` if
  opened in full, `false` if only as a statement). "K accepts" is the end of the
  guarantee: kernel soundness is not modelled.
* `AxOK d`: no forbidden constant in `d`, and its axioms follow the policy.
* `envHas e n`: the environment with root `e` declares the name `n`.
* `H`: the hash of interface trees (A2). -/
structure Params where
  Accepts : ℕ → ℕ → List (Decl × Bool) → List Decl → Prop
  AxOK : Decl → Prop
  envHas : ℕ → ℕ → Prop
  H : HashFn

/-- A declaration of a dependency, opened in a run: the dependency's journal, the
declaration, whether it is opened in full, and its audit path in the dependency's
interface. -/
structure Opening where
  dep : Journal
  decl : Decl
  full : Bool
  path : Path

/-- The private input of a run. -/
structure Input where
  /-- `self_id`: the image required of the dependencies. The guest cannot know its own
  image ID; the verifier checks this field instead. -/
  self : ℕ
  env : ℕ
  user : List Decl
  deps : List Journal
  opened : List Opening
  kernels : List ℕ
  exports : List ℕ
  /-- The interface: the exports and their cone. -/
  iface : List Decl
  owner : ℕ
  module : ℕ
  isPublic : Bool
  salt : ℕ

/-- Every declaration a run can refer to: its own, and the opened ones of its
dependencies. -/
def Input.pool (inp : Input) : List Decl := inp.user ++ inp.opened.map (·.decl)

/-- The names of the pool. -/
def Input.names (inp : Input) : List ℕ := inp.pool.map (·.name)

/-- Declaration `d` is shown in full in this run: it is the run's own, or opened in full. -/
def Input.inFull (inp : Input) (d : Decl) : Prop :=
  d ∈ inp.user ∨ ∃ o ∈ inp.opened, o.decl = d ∧ o.full = true

/-- The interface tree: proof-free entries if public; full entries and the salt leaf if
private. -/
def ifaceTree (inp : Input) : Tree :=
  if inp.isPublic then Tree.ofList (inp.iface.map (entryOf true))
  else .node (.salt inp.salt) (Tree.ofList (inp.iface.map (entryOf false)))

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

/-- The checks of a run on its input (steps 1–6), apart from those on the witness. -/
structure Checks (P : Params) (inp : Input) : Prop where
  /-- Steps 1–2: each dependency was made by the same image, over the same environment,
  and is private. -/
  deps_ok : ∀ d ∈ inp.deps, d.self = inp.self ∧ d.env = inp.env ∧ d.isPublic = false
  /-- Step 2: each opened declaration is an entry of its dependency's interface. -/
  opened_ok : ∀ o ∈ inp.opened, o.dep ∈ inp.deps ∧
    P.H.climb o.path (P.H.leaf (entryOf false o.decl)) = o.dep.iface
  /-- No name is declared twice in the run. -/
  names_unique : inp.names.Nodup
  /-- Step 3: each chosen kernel accepts the module. -/
  kernels_accept : ∀ k ∈ inp.kernels,
    P.Accepts k inp.env (inp.opened.map fun o ↦ (o.decl, o.full)) inp.user
  /-- Step 4: no forbidden constants; axiom policy. -/
  axioms_ok : ∀ d ∈ inp.user, P.AxOK d
  /-- Step 5: the interface contains the exports, and only declarations of the run. -/
  exports_in : ∀ n ∈ inp.exports, ∃ d ∈ inp.iface, d.name = n
  iface_in_pool : inp.iface ⊆ inp.pool
  /-- Step 5: the interface lists each name once. -/
  iface_distinct : (inp.iface.map (·.name)).Nodup
  /-- Step 5, the cone is closed: a name that an interface declaration's meaning depends
  on is resolved as the kernel resolves it. If the run declares it, that declaration is
  in the interface; otherwise the environment declares it. -/
  closed : ∀ d ∈ inp.iface, ∀ n ∈ coneRefs d,
    (n ∈ inp.names → ∃ d' ∈ inp.iface, d'.name = n) ∧ (n ∉ inp.names → P.envHas inp.env n)
  /-- Step 5: definitions in the interface are shown in full (a dependency definition
  opened only as a statement would hide its meaning). -/
  defs_in_full : ∀ d ∈ inp.iface, d.isThm = false → inp.inFull d
  /-- Step 5, final run: no interface name is also an environment name (absence proofs). -/
  no_shadowing : inp.isPublic = true → ∀ d ∈ inp.iface, ¬ P.envHas inp.env d.name
  /-- Step 6: at least one kernel accepted every run of the tree. -/
  kernels_nonempty : (out P inp).kernels ≠ []

/-- What the witness `w` of a run must contain (steps 2 and 7). -/
structure InWitness (inp : Input) (J : Journal) (w : Msg) : Prop where
  /-- Step 2: the receipt of each dependency, of image `self`. -/
  dep_receipts : ∀ d ∈ inp.deps, Msg.zk inp.self (.jr d) ⊏ w
  /-- Step 7: the approval of each dependency of another owner, by that owner. -/
  dep_approvals : ∀ d ∈ inp.deps, d.owner ≠ inp.owner → Msg.sig d.owner (.jr d) ⊏ w
  /-- Step 7: in a final run, the owner's approval of the journal. -/
  final_approval : inp.isPublic = true → Msg.sig inp.owner (.jr J) ⊏ w

/-- A run of Margin's image on witness `w` commits `J`: for some input, `J` is computed
from it, the checks pass, and the witness contains what they need. -/
def Spec (P : Params) (w : Msg) (J : Journal) : Prop :=
  ∃ inp : Input, J = out P inp ∧ Checks P inp ∧ InWitness inp J w

/-- **Assumption A5 (the guest is correct).** An image in `Good` (a build of Margin's
guest) commits only what `Spec` allows. Any other image commits any bytes. -/
def guest (P : Params) (Good : ℕ → Prop) : Guest where
  Run i w j := Plain j ∧ (Good i → ∃ J, j = .jr J ∧ Spec P w J)
  run_plain h := h.1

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

/-- An opened leaf: an entry and its audit path. -/
abbrev Leaf := Entry × Path

/-- The verifier accepts journal `J` of receipt `zk i (jr J)`, with trust lists `L`,
signatures `sigs` on them, and `leaves`. The fields follow `docs/protocol.md`,
"Verification". -/
structure VAccepts (P : Params) (V : Policy) (L : TrustLists) (sigs : Msg) (i : ℕ)
    (J : Journal) (leaves : List Leaf) : Prop where
  /-- At least `threshold` distinct trusted signers signed `L`. -/
  signed : ∃ S : List ℕ, S.Nodup ∧ V.threshold ≤ S.length ∧ S ⊆ V.signers ∧
    ∀ s ∈ S, Msg.sig s (.lists L) ⊏ sigs
  /-- `L` is recent enough. -/
  recent : V.minSeq ≤ L.sequence
  /-- 1, 4: `L` lists image `i`, with every kernel that `J` lists. -/
  image_listed : ∃ ks, (i, ks) ∈ L.checkers ∧ J.kernels ⊆ ks
  /-- 2: `J` is public. -/
  is_public : J.isPublic = true
  /-- 3: the image that `J` required of its dependencies is the receipt's image. -/
  self_ok : J.self = i
  /-- 5: for every clause of the policy, `J` lists at least one of its kernels. -/
  policy_ok : ∀ c ∈ V.require, ∃ k ∈ c, k ∈ J.kernels
  /-- 6: `L` lists the environment. -/
  env_listed : J.env ∈ L.envs
  /-- 7: these are all the leaves: as many as `J.size`, with distinct names, each on the
  interface root. -/
  all_leaves : leaves.length = J.size
  distinct : (leaves.map (·.1.name)).Nodup
  on_root : ∀ e ∈ leaves, P.H.climb e.2 (P.H.leaf e.1) = J.iface

/-- **Assumption A4 (correct lists).** What honest list signers sign: every listed image
is a build of Margin's guest, and every listed root is a correct environment. -/
def ListOK (Good GoodEnv : ℕ → Prop) (L : TrustLists) : Prop :=
  (∀ c ∈ L.checkers, Good c.1) ∧ ∀ e ∈ L.envs, GoodEnv e

/-! ## 8. The conclusions -/

/-- A journal `j` is valid for image `i`: some witness `w` makes `i` commit it; every
signature in `w` by an uncompromised principal was approved by that principal; and every
receipt of image `i` in `w` is valid too. -/
inductive Valid (G : Guest) (KP : ℕ → Prop) (Ap : ℕ → Msg → Prop) (i : ℕ) : Msg → Prop
  | mk (w j : Msg) : G.Run i w j → (∀ a m, Msg.sig a m ⊏ w → ¬ KP a → Ap a m) →
      (∀ d, Msg.zk i d ⊏ w → Valid G KP Ap i d) → Valid G KP Ap i j

/-- Owner `y` is accounted for in a journal of owner `o` with uses `U`: `y` is `o`, or
some module of `y` is listed in `U`. -/
def Listed (o : ℕ) (U : List (ℕ × ℕ × ℕ)) (y : ℕ) : Prop :=
  y = o ∨ ∃ u ∈ U, u.2.2 = y

/-- The tree of runs behind journal `J` of image `i` is good, for root owner `o`, kernels
`Ks` and uses `U`: every run in it was made by image `i` and passed its checks; every
kernel in `Ks` accepted every run; and wherever the owner changes, the new owner is
accounted for in `U` and, if uncompromised, approved the module. -/
inductive TreeOK (P : Params) (i : ℕ) (KP : ℕ → Prop) (Ap : ℕ → Msg → Prop) (o : ℕ)
    (Ks : List ℕ) (U : List (ℕ × ℕ × ℕ)) : Journal → Prop
  | mk (inp : Input) :
      inp.self = i →
      Checks P inp →
      (∀ k ∈ Ks, P.Accepts k inp.env (inp.opened.map fun o ↦ (o.decl, o.full)) inp.user) →
      (∀ d ∈ inp.deps, d.owner ≠ inp.owner →
        Listed o U d.owner ∧ (¬ KP d.owner → Ap d.owner (.jr d))) →
      (∀ d ∈ inp.deps, TreeOK P i KP Ap o Ks U d) →
      TreeOK P i KP Ap o Ks U (out P inp)

/-- What a reader needs from the published entries `E` of an interface over environment
`e`: they **fix the meaning of every statement**.

* every name an entry mentions is an entry's name or an environment name;
* no entry's name is an environment name (no shadowing);
* every definition is shown with its body. -/
structure FixesMeaning (P : Params) (e : ℕ) (E : List Entry) : Prop where
  closed : ∀ x ∈ E, ∀ n ∈ x.refs, (∃ y ∈ E, y.name = n) ∨ P.envHas e n
  no_shadowing : ∀ x ∈ E, ¬ P.envHas e x.name
  defs_shown : ∀ x ∈ E, x.isThm = false → x.body ≠ none

end MarginModel
