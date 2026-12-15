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
8. The conclusions: valid receipts and good trees.

Where `docs/protocol.md` and this file differ, this file is what is proved.
-/
import StrandsLean.Common.EmbeddedTraceStrands
import StrandsLean.Common.Bundles
import Mathlib.Logic.Function.Basic

namespace MarginModel

open StrandsLean

/-! ## 1. Data

Principals, images, kernels, names, statements and hash values are natural numbers. -/

/-- A declaration of a module: name, statement (type), body (value or proof), kind, and
recorded axioms. -/
structure Decl where
  name : ℕ
  stmt : ℕ
  body : ℕ
  isThm : Bool
  axioms : List ℕ
  deriving DecidableEq, Repr

/-- An interface entry. `body = none`: the proof is left out. -/
structure Entry where
  name : ℕ
  stmt : ℕ
  body : Option ℕ
  isThm : Bool
  axioms : List ℕ
  deriving DecidableEq, Repr

/-- The entry of declaration `d`. A private interface (`pub = false`, a module run)
commits to the full declaration; a public one (a final run) leaves out the proofs of
theorems. -/
def entryOf (pub : Bool) (d : Decl) : Entry where
  name := d.name
  stmt := d.stmt
  body := if pub && d.isThm then none else some d.body
  isThm := d.isThm
  axioms := d.axioms

/-- A journal, version 4, without `version` and `note` (they play no role here).
`uses` holds `(iface_root, module, owner)` triples. -/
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

/-- Trust lists (`checkers.json` and `envs.json` together): a sequence number, the
accepted images with the kernels each contains, and the accepted environment roots. -/
structure TrustLists where
  sequence : ℕ
  checkers : List (ℕ × List ℕ)
  envs : List ℕ
  deriving DecidableEq, Repr

/-! ## 2. Interface trees and their hash -/

/-- The shape of an interface tree. -/
inductive Tree where
  | empty : Tree
  | leaf : Entry → Tree
  | node : Tree → Tree → Tree

/-- The entries of a tree, left to right. -/
def Tree.leaves : Tree → List Entry
  | .empty => []
  | .leaf e => [e]
  | .node l r => l.leaves ++ r.leaves

/-- The tree the guest builds from its entries. (The real tree is balanced; only the set
of leaves matters here.) -/
def Tree.ofList : List Entry → Tree
  | [] => .empty
  | e :: es => .node (.leaf e) (Tree.ofList es)

/-- **Assumption A2.** The hash of interface trees, with domain separation (the `0x00` and
`0x01` prefixes of RFC 9162): leaf, node and empty hashes are injective and never
coincide. -/
structure HashFn where
  leaf : Entry → ℕ
  node : ℕ → ℕ → ℕ
  empty : ℕ
  leaf_inj : Function.Injective leaf
  node_inj : ∀ {a b c d}, node a b = node c d → a = c ∧ b = d
  leaf_ne_node : ∀ e a b, leaf e ≠ node a b
  empty_ne_node : ∀ a b, empty ≠ node a b
  empty_ne_leaf : ∀ e, empty ≠ leaf e

/-- The root of a tree. -/
def HashFn.root (H : HashFn) : Tree → ℕ
  | .empty => H.empty
  | .leaf e => H.leaf e
  | .node l r => H.node (H.root l) (H.root r)

/-- An audit path, from the root down: `(true, s)` means "we are the right child and `s`
is the hash of the left sibling". -/
abbrev Path := List (Bool × ℕ)

/-- The root recomputed from a leaf hash and an audit path (what a verifier computes). -/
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

* `Accepts k e deps user`: kernel `k` accepts the declarations `user` over the environment
  with root `e` and the interfaces of the dependency journals `deps`. "K accepts" is the end
  of the guarantee: kernel soundness is not modelled.
* `AxOK d`: no forbidden constant in `d`, and its axioms follow the policy.
* `H`: the hash of interface trees (A2). -/
structure Params where
  Accepts : ℕ → ℕ → List Journal → List Decl → Prop
  AxOK : Decl → Prop
  H : HashFn

/-- The private input of a run. -/
structure Input where
  env : ℕ
  user : List Decl
  kernels : List ℕ
  deps : List Journal
  owner : ℕ
  module : ℕ
  isPublic : Bool

/-- The `uses` that dependency `d` adds to a run of `owner`: `d` itself if its owner is
another, and everything `d` uses. -/
def usesOf (owner : ℕ) (d : Journal) : List (ℕ × ℕ × ℕ) :=
  (if d.owner = owner then [] else [(d.iface, d.module, d.owner)]) ++ d.uses

/-- The journal that a run of image `i` on input `inp` commits (steps 6 and 8):
`kernels` is the chosen kernels intersected with those of every dependency. -/
def out (P : Params) (i : ℕ) (inp : Input) : Journal where
  self := i
  kernels := inp.kernels.filter fun k ↦ inp.deps.all fun d ↦ decide (k ∈ d.kernels)
  env := inp.env
  owner := inp.owner
  uses := inp.deps.flatMap (usesOf inp.owner)
  module := inp.module
  isPublic := inp.isPublic
  iface := P.H.root (Tree.ofList (inp.user.map (entryOf inp.isPublic)))

/-- The checks of Margin's image `i` on witness `w`, committing `J`:

* steps 1–2: each dependency is a journal of the same image, over the same environment,
  private, and its receipt is in the witness;
* step 3: each chosen kernel accepts the module;
* step 4: no forbidden constants; axiom policy;
* steps 6, 8: the journal is computed from the input (`out`);
* step 7: a dependency of another owner carries that owner's signature; a public (final)
  run carries its own owner's signature. -/
def Spec (P : Params) (i : ℕ) (w : Msg) (J : Journal) : Prop :=
  ∃ inp : Input, J = out P i inp ∧
    (∀ d ∈ inp.deps, d.self = i ∧ d.env = inp.env ∧ d.isPublic = false ∧
      Msg.zk i (.jr d) ⊏ w) ∧
    (∀ k ∈ inp.kernels, P.Accepts k inp.env inp.deps inp.user) ∧
    (∀ d ∈ inp.user, P.AxOK d) ∧
    (∀ d ∈ inp.deps, d.owner ≠ inp.owner → Msg.sig d.owner (.jr d) ⊏ w) ∧
    (inp.isPublic = true → Msg.sig inp.owner (.jr J) ⊏ w)

/-- **Assumption A5 (the guest is correct).** An image in `Good` (a build of Margin's
guest) commits only what `Spec` allows. Any other image commits any bytes. -/
def guest (P : Params) (Good : ℕ → Prop) : Guest where
  Run i w j := Plain j ∧ (Good i → ∃ J, j = .jr J ∧ Spec P i w J)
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

/-- The verifier accepts journal `J` of receipt `zk i (jr J)`, with trust lists `L`,
signatures `sigs` on them, and opened `leaves`, when:

* at least `threshold` distinct trusted signers signed `L`;
* `L` is recent enough;
* `L` lists image `i` and the environment root of `J`;
* `J` is public;
* for every clause of the policy, `J` lists at least one of its kernels;
* every leaf climbs, by its audit path, to the interface root of `J`. -/
def VAccepts (P : Params) (V : Policy) (L : TrustLists) (sigs : Msg) (i : ℕ) (J : Journal)
    (leaves : List (Entry × Path)) : Prop :=
  (∃ S : List ℕ, S.Nodup ∧ V.threshold ≤ S.length ∧ S ⊆ V.signers ∧
    ∀ s ∈ S, Msg.sig s (.lists L) ⊏ sigs) ∧
  V.minSeq ≤ L.sequence ∧
  (∃ ks, (i, ks) ∈ L.checkers) ∧
  J.env ∈ L.envs ∧
  J.isPublic = true ∧
  (∀ c ∈ V.require, ∃ k ∈ c, k ∈ J.kernels) ∧
  ∀ e ∈ leaves, P.H.climb e.2 (P.H.leaf e.1) = J.iface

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

/-- The tree of runs behind journal `J` of image `i` is good: every run in it passed the
checks of steps 1–4; every kernel in `Ks` accepted every run; every dependency of another
owner is listed in `U` and, if its owner is uncompromised, was approved by that owner. -/
inductive TreeOK (P : Params) (i : ℕ) (KP : ℕ → Prop) (Ap : ℕ → Msg → Prop)
    (Ks : List ℕ) (U : List (ℕ × ℕ × ℕ)) : Journal → Prop
  | mk (inp : Input) :
      (∀ d ∈ inp.deps, d.self = i ∧ d.env = inp.env ∧ d.isPublic = false) →
      (∀ k ∈ Ks, P.Accepts k inp.env inp.deps inp.user) →
      (∀ d ∈ inp.user, P.AxOK d) →
      (∀ d ∈ inp.deps, d.owner ≠ inp.owner →
        (d.iface, d.module, d.owner) ∈ U ∧ (¬ KP d.owner → Ap d.owner (.jr d))) →
      (∀ d ∈ inp.deps, TreeOK P i KP Ap Ks U d) →
      TreeOK P i KP Ap Ks U (out P i inp)

end MarginModel
