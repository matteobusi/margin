/-
# Refinement 4: what checked statements mean

What a statement says (A8); two assumptions about kernels: they resolve names (A6) and
are sound (A7, with statement-only openings: A9); correct environments (A4). The setting
of the properties and their assumptions, bundled (`Setting`, `Assumptions`). Then what
an accepted receipt gives (`Accepted`): the conclusion of the properties.
-/
module

public import MarginModel.Protocol.Verifier

@[expose] public section

namespace MarginModel

open StrandsLean

variable {σ : Syntax}

/-! ## Kernels

What a statement says depends on what its names mean (A8). Then two assumptions about
kernels; the properties that need them take them as hypotheses. -/

/-- The meaning of `x` depends on name `n`, when names mean `M n`: `x` mentions `n`, or
mentions a name whose meaning depends on `n`. -/
inductive DependsOn (M : σ.Name → Option (Entry σ)) (x : Entry σ) : σ.Name → Prop
  | ref (n : σ.Name) : n ∈ x.refs → DependsOn M x n
  | step (m n : σ.Name) (y : Entry σ) : DependsOn M x m → M m = some y → n ∈ y.refs →
      DependsOn M x n

/-- What statements mean: whether entry `e` holds when names mean `M`. Any proposition:
the model does not fix a logic. -/
structure Semantics (σ : Syntax) where
  Holds : (σ.Name → Option (Entry σ)) → Entry σ → Prop

/-- **Assumption A8 (meaning is local).** Whether an entry holds depends only on what the
names it reaches mean: a name means what its declaration says, and a declaration
mentions only the names in its `refs`. -/
def Semantics.Local (S : Semantics σ) : Prop :=
  ∀ M M' e, (∀ n, DependsOn M e n → M n = M' n) → S.Holds M e → S.Holds M' e

/-- How environment `e` reads names: as its declarations. -/
def envMeaning (P : Params σ) (e : Hash) (n : σ.Name) : Option (Entry σ) := (P.envDecl e n).map meaning

/-- **Assumption A6 (kernels resolve names),** for the kernels in `Sound`. Given a
well-scoped context (K1, which the guest guarantees: kernels trust their context), a
sound kernel accepts a module only if the context followed by the module is well scoped:
it refuses unknown and duplicate names in the module. -/
def KernelsResolve (P : Params σ) (Sound : Kernel → Prop) : Prop :=
  ∀ k ctx user, Sound k → P.Accepts k ctx user → WellScoped ctx →
    WellScoped (ctx ++ user.map meaning)

/-- K3: reading `M` gives every built-in name it defines its standard declaration. -/
def BuiltinsStd (P : Params σ) (M : σ.Name → Option (Entry σ)) : Prop :=
  ∀ n y, M n = some y → n ∈ P.builtinNames → ∃ b ∈ P.builtins, y = meaning b

/-- Reading `M` completes reading `K`: it reads every name `K` reads, as `K` does or with
the body `K` does not see (a statement-only opening, completed by its declaration). -/
def Completes (K M : σ.Name → Option (Entry σ)) : Prop :=
  ∀ n y, K n = some y → M n = some y ∨ ∃ y', M n = some y' ∧ y = y'.stmtOnly

/-- **Assumption A7 (kernels are sound),** for the kernels in `Sound`. A kernel reads
names as the first declaration of that name in the context, then in the module; some
context entries may be statements only. Given a well-scoped context (K1), take any
reading `M` that completes the kernel's, in which built-in names are standard (K3) and
every context name with allowed axioms holds. If the module is safe and has no axioms
(K4), every declaration a sound kernel accepts that records the axioms of what it
mentions, all allowed, holds in `M`. (K4 lets a kernel that accepts axioms in a module be
sound.)

Reading over every completion is A9: a statement-only opening says no more than the
declaration it comes from, so what is proved from the statement holds of any value that
satisfies it. With no statement-only openings, `M` is the kernel's own reading, or reads
more names. -/
def KernelsSound (P : Params σ) (S : Semantics σ) (Sound : Kernel → Prop) : Prop :=
  ∀ k ctx user, Sound k → P.Accepts k ctx user → WellScoped ctx →
    ∀ M, Completes (resolve (ctx ++ user.map meaning)) M → BuiltinsStd P M →
    (∀ y ∈ ctx, ∀ y', M y.name = some y' → y'.axioms ⊆ P.Ax → S.Holds M y') →
    (∀ d ∈ user, d.isAxiom = false) → (∀ d ∈ user, d.safe = true) → ∀ d ∈ user, axiomsOf (resolve (ctx ++ user.map meaning)) d ⊆ d.axioms → d.axioms ⊆ P.Ax →
      S.Holds M (meaning d)

/-- **Assumption A7, the verifier's part.** Some clause of the verifier's policy has only
sound kernels, so every journal it accepts lists a sound kernel. -/
def SoundPolicy (V : Policy) (Sound : Kernel → Prop) : Prop :=
  ∃ c ∈ V.require, ∀ k ∈ c, Sound k

/-- Correct environments are closed (part of A4): their declarations mention only their
own names. -/
def EnvsClosed (P : Params σ) (GoodEnv : Hash → Prop) : Prop :=
  ∀ e n d, GoodEnv e → P.envDecl e n = some d → ∀ m ∈ (meaning d).refs, P.envDecl e m ≠ none

/-- What correct environments are (part of A4). -/
structure EnvsCorrect (P : Params σ) (S : Semantics σ) (GoodEnv : Hash → Prop) : Prop where
  /-- Every safe declaration with allowed axioms holds, its names read as the
  environment's. (An environment may have an axiom that states `False`; it is not
  allowed. A declaration that is not safe may state anything.) -/
  holds : ∀ e n d, GoodEnv e → P.envDecl e n = some d → d.safe = true → d.axioms ⊆ P.Ax →
    S.Holds (envMeaning P e) (meaning d)
  /-- The allowed axioms are environment declarations. -/
  axioms : ∀ e n, GoodEnv e → n ∈ P.Ax → P.envDecl e n ≠ none
  /-- Built-in names are their standard declarations. -/
  builtins : ∀ e n d, GoodEnv e → P.envDecl e n = some d → n ∈ P.builtinNames →
    d ∈ P.builtins
  closed : EnvsClosed P GoodEnv

/-! ## The setting and the assumptions -/

/-- **A setting**: what the properties are about. The parameters of the protocol version
(`P`); the images that are builds of Margin's guest (`Good`) and the correct environments
(`GoodEnv`); the principals whose keys are compromised (`KP`); what each honest principal
decides to sign (`Ap`); and the verifier's configuration (`V`). -/
structure Setting (σ : Syntax) where
  P : Params σ
  Good : Image → Prop
  GoodEnv : Hash → Prop
  KP : Principal → Prop
  Ap : Principal → Msg → Prop
  V : Policy

/-- **The assumptions** about setting `X` that the properties need, for a semantics `S` of
statements and the kernels in `Sound`. Each property takes only those it uses. -/
structure Assumptions (X : Setting σ) (S : Semantics σ) (Sound : Kernel → Prop) : Prop where
  /-- A4: the trust lists the verifier relies on are correct. -/
  lists : TrustedLists X.KP X.Ap X.Good X.GoodEnv X.V
  /-- A4: correct environments are what they claim. -/
  envs_correct : EnvsCorrect X.P S X.GoodEnv
  /-- A6: the kernels in `Sound` resolve names. -/
  kernels_resolve : KernelsResolve X.P Sound
  /-- A7 and A9: the kernels in `Sound` are sound. -/
  kernels_sound : KernelsSound X.P S Sound
  /-- A7, the verifier's part: some clause of its policy has only kernels in `Sound`. -/
  sound_policy : SoundPolicy X.V Sound
  /-- A8: meaning is local. -/
  meaning_local : S.Local

/-! ## The conclusions -/

/-- How the kernels of run `inp` resolve a name: in the context, then in the module. -/
def Input.kernelMeaning {P : Params σ} (inp : Input P) : σ.Name → Option (Entry σ) :=
  resolve (inp.context ++ inp.user.map meaning)

/-- How a reader resolves a name in a statement: as the environment's declaration if the
environment has one (a reader trusts the names of the library), otherwise as a published
leaf. -/
def readerMeaning (P : Params σ) (e : Hash) (E : List (Entry σ)) (n : σ.Name) : Option (Entry σ) :=
  match P.envDecl e n with
  | some d => some (meaning d)
  | none => resolve E n

/-- How run `inp` reads names in full: as the kernels do, but with the environment
declarations in full (the kernels may have seen only their statements); and names the
kernels do not see (those mentioned by bodies they did not see) as the environment's. -/
def Input.fullMeaning (P : Params σ) (inp : Input P) (n : σ.Name) : Option (Entry σ) :=
  match resolve (inp.envOpened.map meaning ++ inp.pool) n with
  | some y => some y
  | none => envMeaning P inp.env n

/-- The published entries `E` of the final run `inp` **mean what the kernels checked**:

* each entry is what the kernels had under each name it defines;
* each name an entry mentions means something to a reader: an environment declaration
  or another entry;
* each name an entry defines, and every name its meaning depends on, means the same to a
  reader as to the run, read in full. -/
structure SameMeaning (P : Params σ) (inp : Input P) (E : List (Entry σ)) : Prop where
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
structure Accepted (X : Setting σ) (i : Image) (J : Journal) (shown : List (Entry σ)) : Prop where
  good_image : X.Good i
  good_env : X.GoodEnv J.env
  owner_approved : ¬ X.KP J.owner → X.Ap J.owner (approval .publish J)
  uses_approved : UsesApproved X.KP X.Ap J
  leaves_axioms : ∀ x ∈ shown, x.axioms ⊆ X.P.Ax
  policy : ∀ c ∈ X.V.require, ∃ k ∈ c, k ∈ J.kernels
  final_run : ∃ inp, J = out X.P inp ∧ RunOK X.P i X.KP X.Ap J.env J.kernels inp ∧
    (∀ r, InTree X.P inp r → r.owner ≠ J.owner → ∃ u ∈ J.uses, u.2.2 = r.owner) ∧
    shown = inp.iface ∧
    (∀ Sound, SoundPolicy X.V Sound → KernelsResolve X.P Sound → EnvsClosed X.P X.GoodEnv →
      SameMeaning X.P inp shown)

end MarginModel
