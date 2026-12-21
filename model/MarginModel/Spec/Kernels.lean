/-
# Layer 2, part 5: layer 1's kernels and seals, for Margin

Layer 1's soundness is about kernels: every statement a verifier accepts was checked by
every kernel the receipt lists. Here is what that means for Margin:

* a statement (`Stmt`) is an entry read in an environment: the environment's names mean
  its declarations, and the other names the entry reaches mean what its `reading` says.
  So a statement means the same wherever it is read;
* a kernel accepts a statement (`kernels`) when it accepted a module that declares it, in
  a context of statements, names read as the kernel read them;
* the base (`envBase`) is the environment's safe declarations with allowed axioms;
* a receipt claims (`claims`) the entries its interface root commits to, read as a reader
  reads them.

And the other parameters of layer 1 that are about inputs and journals: runs that show
the same (`SameView`); runs that show the same but for sealed leaves (`Sealed`); and what
a journal shows to someone without some leaves' keys (`blind`: the journal, with those
leaves taken out of its roots; A3).

`Proofs/Checked.lean` proves that runs of Margin's guest claim only checked statements,
and that checked statements are true under the assumptions (`checked_true`).
-/
module

public import MarginModel.Spec.Meaning

@[expose] public section

namespace MarginModel

open StrandsLean

variable {σ : Syntax}

/-- **A statement**: entry `entry`, read in environment `env`. A name the environment
defines means its declaration; another name means what `reading` says. -/
structure Stmt (σ : Syntax) where
  env : Hash
  entry : Entry σ
  reading : σ.Name → Option (Entry σ)

/-- How statement `s` reads names: as its environment's declarations, then as its
reading. -/
def Stmt.read (P : Params σ) (s : Stmt σ) (n : σ.Name) : Option (Entry σ) :=
  (envMeaning P s.env n).or (s.reading n)

/-- Statement `s` holds, for the semantics `S`. -/
def Stmt.Holds (P : Params σ) (S : Semantics σ) (s : Stmt σ) : Prop :=
  S.Holds (s.read P) s.entry

/-- Name `n` is one that entry `x` reaches outside environment `e`, names read as `M`: `x`
mentions it, or an entry it reaches mentions it. Declarations of `e` are not followed. -/
inductive Reaches (P : Params σ) (e : Hash) (M : σ.Name → Option (Entry σ)) (x : Entry σ) :
    σ.Name → Prop
  | ref (n : σ.Name) : n ∈ x.refs → P.envDecl e n = none → Reaches P e M x n
  | step (m n : σ.Name) (y : Entry σ) : Reaches P e M x m → M m = some y → n ∈ y.refs →
      P.envDecl e n = none → Reaches P e M x n

open Classical in
/-- Entry `x`, read in environment `e` with names read as `M`, as a statement: the
reading keeps `M` on the names `x` reaches outside `e`, and nothing else. -/
noncomputable def close (P : Params σ) (e : Hash) (M : σ.Name → Option (Entry σ)) (x : Entry σ) :
    Stmt σ :=
  ⟨e, x, fun n ↦ if Reaches P e M x n then M n else none⟩

/-- **Margin's kernels, as layer 1's.** Kernel `k` accepts proof `p` of statement `s` in
context `ctx` if `k` accepted a module `user` after context entries `cx`, and `s` is a
declaration `d` of the module, with proof `p` (its body), read as `M`, where:

* `M` completes what the kernel read (it may add the bodies of statement-only openings),
  reads the environment's names as the environment's declarations, and reads a built-in
  name only if the environment declares it;
* the context is well scoped (K1); the module has no axiom and only safe declarations
  (K4); `d` records the axioms of what it mentions, all allowed;
* each context entry with allowed axioms, read as `M`, is in `ctx`. (So a context entry
  with other axioms, say an environment lemma that uses `sorryAx`, is not in `ctx`: `d`
  does not mention it, and A7 says that a sound kernel's answer does not rest on it.) -/
def kernels (P : Params σ) : Abstract.Kernels where
  Id := Kernel
  Stmt := Stmt σ
  Proof := σ.Term
  Accepts k ctx s p := ∃ (cx : List (Entry σ)) (user : List (Decl σ))
      (M : σ.Name → Option (Entry σ)) (d : Decl σ),
    P.Accepts k cx user ∧ d ∈ user ∧ s = close P s.env M (meaning d) ∧ p = d.body ∧
    Completes (resolve (cx ++ user.map meaning)) M ∧
    (∀ n d', P.envDecl s.env n = some d' → M n = some (meaning d')) ∧
    (∀ n y, M n = some y → n ∈ P.builtinNames → P.envDecl s.env n ≠ none) ∧
    WellScoped cx ∧ (∀ d ∈ user, d.isAxiom = false ∧ d.safe = true) ∧
    axiomsOf (resolve (cx ++ user.map meaning)) d ⊆ d.axioms ∧ d.axioms ⊆ P.Ax ∧
    ∀ y ∈ cx, ∀ y', M y.name = some y' → y'.axioms ⊆ P.Ax → close P s.env M y' ∈ ctx

/-- **The base of environment `e`**: its safe declarations with allowed axioms, as
statements in `e`. -/
def envBase (P : Params σ) (e : Hash) (s : Stmt σ) : Prop :=
  s.env = e ∧ ∃ n d, P.envDecl e n = some d ∧ d.safe = true ∧ d.axioms ⊆ P.Ax ∧
    s.entry = meaning d

open Classical in
/-- The entries that interface root `J.iface` commits to as public leaves, if any. -/
noncomputable def ifaceOf (P : Params σ) (J : Journal) : List (Entry σ) :=
  if h : ∃ E : List (Entry σ), P.C.commit (E.map .pub) = J.iface then h.choose else []

/-- **What a receipt of image `i` with journal `J` claims**: if `J` is its own
(`J.self = i`) and over a correct environment, the entries its interface root commits to, read in its environment as a
reader reads them: other names as the other entries. -/
noncomputable def claims (P : Params σ) (i : Image) (J : Journal) : List (Stmt σ) :=
  open Classical in
  if J.self = i ∧ P.GoodEnv J.env then
    (ifaceOf P J).map (close P J.env (readerMeaning P J.env (ifaceOf P J)))
  else []

/-! ## What a receipt shows, and what it keeps private -/

/-- Runs `inp` and `inp'` show the same, but perhaps for their leaves and `uses`: the same
image, environment, owner, module name and purpose, as many leaves, and the same kernels
in their journals. -/
def SameFrame {P : Params σ} (inp inp' : Input P) : Prop :=
  inp.self = inp'.self ∧ inp.env = inp'.env ∧ inp.owner = inp'.owner ∧
    inp.module = inp'.module ∧ inp.isPublic = inp'.isPublic ∧
    inp.iface.length = inp'.iface.length ∧ (out P inp).kernels = (out P inp').kernels

/-- **Runs with the same view** show the same, leaves and `uses` included. Everything else
is private, and may differ: the proofs, the declarations that are not in the interface
(private lemmas), what the run opens of the environment and of its dependencies, and
its dependencies themselves, as far as `uses` does not name them (modules of the same
owner). -/
def SameView {P : Params σ} (inp inp' : Input P) : Prop :=
  SameFrame inp inp' ∧ (out P inp).uses = (out P inp').uses ∧
    ifaceLeaves P inp = ifaceLeaves P inp'

/-- The leaves without those salted with a key `leafSalt m k`, `k ∈ ks`. -/
def unsealed (P : Params σ) (m : ℕ) (ks : List ℕ) (ls : List (Leaf σ)) : List (Leaf σ) :=
  ls.filter fun
    | .pub _ => true
    | .priv h _ => h ∉ ks.map (P.leafSalt m)

open Classical in
/-- What an interface root shows to someone without the keys `leafSalt m k`, `k ∈ ks`: the
root of the other leaves. -/
noncomputable def blindRoot (P : Params σ) (m : ℕ) (ks : List ℕ) (h : Hash) : Hash :=
  if hex : ∃ ls : List (Leaf σ), P.C.commit ls = h then P.C.commit (unsealed P m ks hex.choose)
  else h

/-- **What journal `J` shows to someone without the keys `leafSalt m k`, `k ∈ ks`** (A3):
`J`, with the leaves under those keys taken out of every root in it: its own, and those
of the modules it uses. -/
noncomputable def blind (P : Params σ) (m : ℕ) (ks : List ℕ) (J : Journal) : Journal :=
  { J with
    iface := blindRoot P m ks J.iface
    uses := J.uses.map fun u ↦ (blindRoot P m ks u.1, u.2) }

/-- **Runs that agree but for sealed leaves**: they show the same, but for leaves salted
with a key `leafSalt m k`, `k ∈ ks`, in their own interface or in that of a module they
use. The sealed leaves may differ in everything, names included. -/
def Sealed {P : Params σ} (m : ℕ) (ks : List ℕ) (inp inp' : Input P) : Prop :=
  SameFrame inp inp' ∧
    (out P inp).uses.map (fun u ↦ (blindRoot P m ks u.1, u.2)) =
      (out P inp').uses.map (fun u ↦ (blindRoot P m ks u.1, u.2)) ∧
    unsealed P m ks (ifaceLeaves P inp) = unsealed P m ks (ifaceLeaves P inp')

end MarginModel
