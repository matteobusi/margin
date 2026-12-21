/-
# Layer 2, part 2: Margin's guest

What Margin's image checks, one check at a time (`Check.holds`), and the guest that
runs the checks (`guest`, assumption A4).

Then the invariant the guest keeps (`GoodTree`: the journal was committed by a good tree
of runs, `RunOK`). It is how layer 2 proves layer 1's goal, not part of the goal:
`Proofs/Tree.lean` proves that the guest keeps it (`guest_preserves`), so every journal a
verifier receives from a good image has it (`received_inv`).
-/
module

public import MarginModel.Spec.Data

@[expose] public section

namespace MarginModel

open StrandsLean

variable {σ : Syntax}

/-! ## What Margin's image checks -/

/-- The parameters of the model.

* `Accepts k ctx user`: kernel `k` accepts the declarations `user`, added in order after
  the context `ctx` (the meanings of the declarations it is given first).
* `Ax`: the allowed axioms.
* `builtins`: the standard declarations of the names kernels compute on without reading
  their declarations, for every kernel.
* `GoodEnv e`: `e` is the root of a correct environment (A6). The guest cannot tell: the
  verifier accepts only such roots (`envListed`).
* `envDecl e n`: the declaration of the environment with root `e` that defines `n`, if
  any. It means something only if `GoodEnv e`: then a name has at most one declaration,
  and a run can show that a name has none (`fresh`). What a run checks against any other
  root shows nothing.
* `C`: the commitment to interface leaves (A5).
* `leafSalt m k`: the salt of leaf `k` of a private interface whose run has salt `m`.
* `arrange l`: the members of `l`, in the order in which a journal lists its `uses`.

The parameters are the same for every image in `Good`: they are fixed by the protocol
version, and a verifier accepts an image and an environment only of its version (A6). -/
structure Params (σ : Syntax) where
  Accepts : Kernel → List (Entry σ) → List (Decl σ) → Prop
  Ax : List σ.Name
  builtins : List (Decl σ)
  GoodEnv : Hash → Prop
  envDecl : Hash → σ.Name → Option (Decl σ)
  C : Commitment σ
  leafSalt : ℕ → ℕ → Hash
  arrange : List (Hash × Module × Principal) → List (Hash × Module × Principal)
  mem_arrange : ∀ {l u}, u ∈ arrange l ↔ u ∈ l

/-- The names kernels compute on without reading their declarations. -/
def Params.builtinNames (P : Params σ) : List σ.Name := P.builtins.flatMap (·.names)

variable {P : Params σ}

/-- Where an opened declaration comes from: a dependency's journal, the leaf's salt, and
the proof that the leaf is in the dependency's interface. -/
structure Source (P : Params σ) where
  dep : Journal
  salt : Hash
  proof : P.C.Proof

/-- A declaration opened in a run, from one or more dependencies (more than one: a
diamond): its entry, which is what the leaf commits (a theorem's statement, a
definition in full, each with its kind). -/
structure Opening (P : Params σ) where
  entry : Entry σ
  sources : List (Source P)

/-- The private input of a run, for parameters `P`. -/
structure Input (P : Params σ) where
  /-- `self_id`: the image required of the dependencies. The guest cannot know its own
  image ID; the verifier checks this field instead. -/
  self : Image
  env : Hash
  /-- The environment declarations given to the kernels. -/
  envOpened : List (Decl σ)
  /-- The names of those given as statements only: the kernels do not see their values
  (A7). -/
  stmtOnly : List σ.Name := []
  deps : List Journal
  opened : List (Opening P)
  /-- The module's own declarations, in order. -/
  user : List (Decl σ)
  kernels : List Kernel
  exports : List σ.Name
  /-- The interface: the exports and their cone, as entries. Here any list the checks
  allow; the guest of layer 3 computes it (`Input.withCone`, in `Algorithms/Guest.lean`). -/
  iface : List (Entry σ)
  owner : Principal
  module : Module
  isPublic : Bool
  salt : ℕ

/-- The declarations of a run, as entries: the opened ones, then the module's own. -/
def Input.pool (inp : Input P) : List (Entry σ) :=
  inp.opened.map (·.entry) ++ inp.user.map meaning

/-- The names the run's declarations define. -/
def Input.names (inp : Input P) : List σ.Name := MarginModel.names inp.pool

/-- The names the run's environment declarations define. -/
def Input.envNames (inp : Input P) : List σ.Name := inp.envOpened.flatMap (·.names)

/-- What the kernels are given of environment declaration `d`: its meaning, or its
statement only. -/
def Input.envEntry (inp : Input P) (d : Decl σ) : Entry σ :=
  if d.name ∈ inp.stmtOnly then (meaning d).stmtOnly else meaning d

/-- What the kernels are given before the module: the environment declarations, then the
opened ones. -/
def Input.context (inp : Input P) : List (Entry σ) :=
  inp.envOpened.map inp.envEntry ++ inp.opened.map (·.entry)

/-- The interface leaves: public entries in a final run; in a module run, entries, each
with its leaf's salt. -/
def ifaceLeaves (P : Params σ) (inp : Input P) : List (Leaf σ) :=
  if inp.isPublic then inp.iface.map .pub
  else inp.iface.mapIdx fun k e ↦ .priv (P.leafSalt inp.salt k) e

/-- What dependency `d` adds to the `uses` of a run of `owner`: `d` itself and what `d`
uses, except the modules of `owner`. -/
def usesOf (owner : Principal) (d : Journal) : List (Hash × Module × Principal) :=
  ((d.iface, d.module, d.owner) :: d.uses).filter (·.2.2 != owner)

/-- The journal a run commits (steps 7 and 8). `kernels` is the chosen kernels intersected
with those of every dependency; `uses` is in the order of the formats (`arrange`). -/
def out (P : Params σ) (inp : Input P) : Journal where
  self := inp.self
  kernels := inp.kernels.filter fun k ↦ inp.deps.all fun d ↦ decide (k ∈ d.kernels)
  env := inp.env
  owner := inp.owner
  uses := P.arrange (inp.deps.flatMap (usesOf inp.owner))
  module := inp.module
  isPublic := inp.isPublic
  iface := P.C.commit (ifaceLeaves P inp)
  size := inp.iface.length

/-- **Openings are closed, in order, for each of their dependencies.** Every name an
opened declaration mentions is an environment name, its own, or the name of an earlier
opening from the same dependency. With `fresh` in every run, every name then means here
what it meant in each run that checked the declaration. -/
def Input.openedClosed (inp : Input P) : Prop :=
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

/-- What each check requires of input `inp`, on witness `w`. The checks against the
environment's root (`envOpened`, `fresh`, `coneEnv`) tell something of the environment only
if the root is a correct one. -/
def Check.holds (P : Params σ) (w : Msg) (inp : Input P) : Check → Prop
  -- 1. The environment openings are safe and on `env_root`, in dependency order. (A6
  -- vouches only for safe declarations.)
  | .envOpened => ∀ d ∈ inp.envOpened, d.safe = true ∧
      (P.GoodEnv inp.env → ∀ n ∈ d.names, P.envDecl inp.env n = some d)
  | .envClosed => InOrder (inp.envOpened.map inp.envEntry)
  -- 2. Each dependency's receipt is in the witness; it was made by image `self`, over the
  -- same environment, and is private. Each opening is on the root of each of its
  -- dependencies, and openings are closed.
  | .depReceipts => ∀ d ∈ inp.deps, Msg.zk inp.self (.jr d) ⊏ w
  | .depsSameImage => ∀ d ∈ inp.deps, d.self = inp.self
  | .depsSameEnv => ∀ d ∈ inp.deps, d.env = inp.env
  | .depsPrivate => ∀ d ∈ inp.deps, d.isPublic = false
  | .openedOnRoot => ∀ o ∈ inp.opened, o.sources ≠ [] ∧ ∀ s ∈ o.sources,
      s.dep ∈ inp.deps ∧ P.C.verify s.dep.iface (.priv s.salt o.entry) s.proof = true
  | .openedClosed => inp.openedClosed
  -- Every dependency has a declaration opened from it.
  | .depsUsed => ∀ d ∈ inp.deps, ∃ o ∈ inp.opened, d ∈ o.sources.map (·.dep)
  -- 3. No name a module declaration defines is an environment name (absence proofs) or a
  -- built-in name; no name is defined twice.
  | .fresh => P.GoodEnv inp.env → ∀ d ∈ inp.user, ∀ n ∈ d.names, P.envDecl inp.env n = none
  | .notReserved => ∀ d ∈ inp.user, ∀ n ∈ d.names, n ∉ P.builtinNames
  | .namesUnique => (inp.envNames ++ inp.names).Nodup
  -- 4. Every module declaration is safe (A7 is only about safe modules), and none is
  -- assumed: no axiom, no statement form (K4). (That none is assumed is also implied by
  -- `axiomsOK` and `fresh`: an assumed declaration's own name is in its `ax`, and `Ax`
  -- holds environment names.)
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
  | .coneEnv => P.GoodEnv inp.env → ∀ x ∈ inp.iface, ∀ n ∈ x.refs,
      n ∉ inp.names → P.envDecl inp.env n ≠ none
  -- 8. Some kernel accepted every run of the tree.
  | .kernelsNonempty => (out P inp).kernels ≠ []
  -- 9. The approvals where the owner changes.
  | .depApprovals => ∀ d ∈ inp.deps, d.owner ≠ inp.owner → Msg.sig d.owner (approval .cite d) ⊏ w
  | .finalApproval => inp.isPublic = true → Msg.sig inp.owner (approval .publish (out P inp)) ⊏ w

/-- The guest, with checks `run` (for Margin's image: all of them). Its private input is
an `Input`. A good image, on witness `w` and input `inp`, commits only `out P inp`, and
only if `inp` passes those checks. Any other image may commit any plain data (the
attacker's images do anyway: `Pen.forge`). -/
def guestWith (P : Params σ) (Good : Image → Prop) (run : Check → Prop) : Guest (Input P) where
  Run i w inp j := Plain j ∧ (Good i → j = .jr (out P inp) ∧ ∀ c, run c → c.holds P w inp)
  deps inp := inp.deps
  run_plain h := h.1

/-- **Assumption A4 (the guest is correct).** An image in `Good` (a build of Margin's
guest) runs every check. -/
def guest (P : Params σ) (Good : Image → Prop) : Guest (Input P) := guestWith P Good fun _ ↦ True

/-- The checks the properties need. The others (`depsPrivate`, `depsUsed`, `exportsIn`,
`coneEnv`, `kernelsNonempty`) are not needed in the model: `marginNeeded` is a refinement for an
image that skips them. -/
abbrev Check.Needed (c : Check) : Prop :=
  c ∉ [Check.depsPrivate, .depsUsed, .exportsIn, .coneEnv, .kernelsNonempty]

/-! ## The invariant: a good tree of runs -/

/-- Entries in which no name is defined twice, and each entry mentions only names
defined before it, or its own (the rule kernels apply when adding declarations). -/
inductive WellScoped : List (Entry σ) → Prop
  | nil : WellScoped []
  | snoc (E : List (Entry σ)) (e : Entry σ) : WellScoped E → (names (E ++ [e])).Nodup →
      (∀ n ∈ e.refs, n ∈ e.names ∨ n ∈ names E) → WellScoped (E ++ [e])

/-- The run with input `inp` and every run below it are good, for image `i`, environment
`e` and kernels `Ks`. `below d` is the input of the run that made dependency `d`.

* The run was made by image `i`, over environment `e`, and its environment declarations
  are `e`'s.
* Every kernel in `Ks` accepted its module; its declarations record the axioms of what
  they mention, all allowed, and none is an axiom. Its environment declarations and its
  module are safe.
* Every dependency of another owner was approved by that owner, if uncompromised.
* Its context is well scoped (K1), its openings are closed, its own names are neither
  environment names nor built-in names, no name is defined twice, and its interface is
  its declarations. None of its module's declarations is an axiom.
* Every dependency was made by a good run; every declaration the run opens is in the
  interface of each dependency it is opened from (so, by induction, it was checked in
  that run's tree). -/
inductive RunOK (P : Params σ) (i : Image) (KP : Principal → Prop) (Ap : Principal → Msg → Prop)
    (e : Hash) (Ks : List Kernel) : Input P → Prop
  | mk (inp : Input P) (below : Journal → Input P) :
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
      (inp.envNames ++ inp.names).Nodup → (∀ d ∈ inp.user, d.isAxiom = false) →
      RunOK P i KP Ap e Ks inp

/-- Run `r` is in the tree of run `inp`: it is `inp`, or it is in the tree of a run that
committed one of `inp`'s dependencies. -/
inductive InTree (P : Params σ) : Input P → Input P → Prop
  | self (inp : Input P) : InTree P inp inp
  | dep {inp r : Input P} (r' : Input P) : out P r' ∈ inp.deps → InTree P r' r → InTree P inp r

/-- Every module of another owner that journal `J` lists in `uses` was approved by that
owner, if uncompromised. -/
def UsesApproved (KP : Principal → Prop) (Ap : Principal → Msg → Prop) (J : Journal) : Prop :=
  ∀ u ∈ J.uses, ¬ KP u.2.2 → ∃ d : Journal, (d.iface, d.module, d.owner) = u ∧ Ap u.2.2 (approval .cite d)

/-- **The invariant of Margin's image** (with checks `run`): a public journal's owner
approved it; and a journal `J` of image `i` (with `J.self = i`), over a correct
environment, was committed by a run with input `inp`, on witness `w`, that passes the checks; its tree is good for every kernels `Ks` that `J` lists; every module of
another owner in `uses` was approved. -/
def GoodTree (P : Params σ) (run : Check → Prop) (KP : Principal → Prop)
    (Ap : Principal → Msg → Prop) (i : Image) (j : Msg) : Prop :=
  ∀ J, j = .jr J → J.self = i →
    (J.isPublic = true → ¬ KP J.owner → Ap J.owner (approval .publish J)) ∧
    (P.GoodEnv J.env → ∀ Ks, Ks ⊆ J.kernels → ∃ inp w, J = out P inp ∧ (∀ c, run c → c.holds P w inp) ∧
      RunOK P i KP Ap J.env Ks inp ∧ UsesApproved KP Ap J)

/-- **Keeping an invariant.** The images in `Good` keep `Inv`: a run of a good image `i`
commits a message with `Inv i` if the signatures in its witness are authentic, and every
receipt of `i` in its witness has `Inv i`. -/
def Preserves {I : Type} (G : Guest I) (Good : Image → Prop) (KP : Principal → Prop)
    (Ap : Principal → Msg → Prop) (Inv : Image → Msg → Prop) : Prop :=
  ∀ i w x j, Good i → G.Run i w x j → Authentic KP Ap w →
    (∀ d, Msg.zk i d ⊏ w → Inv i d) → Inv i j

end MarginModel
