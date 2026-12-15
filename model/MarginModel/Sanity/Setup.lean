/-
# Sanity checks: the setting

A hash satisfying A2, and toy parameters in which "proving `False`" can be observed:
statement `0` is `False`, a kernel proves it only from a declaration of its context that
states it or with the axiom `0` (`sorryAx`), and the axiom policy refuses axiom `0`.

* Image `7` is Margin's guest; image `9` is the attacker's.
* Environment `5` is correct: `100` is `Real.pi`, `101` is `Real.sin`, whose body
  mentions `Real.pi`. Environment `6` is not: it has a theorem `102` of `False`.
* List signer `2` signs the lists `L0`: image `7` with kernel `0`, environment `5`.
* Nobody is compromised.
-/
import MarginModel.Properties
import Mathlib.Logic.Encodable.Basic
import Mathlib.Logic.Equiv.List
import Mathlib.Data.Nat.Pairing

namespace MarginModel.Sanity

open MarginModel StrandsLean

/-! ## A2 can hold -/

def encDecl (d : Decl) : ℕ :=
  Encodable.encode (d.name, d.stmt, d.body, d.isThm, d.axioms, d.typeRefs, d.valueRefs)

def encEntry (e : Entry) : ℕ :=
  Encodable.encode (e.name, e.stmt, e.body, e.isThm, e.axioms, e.refs)

theorem encDecl_inj : Function.Injective encDecl := by
  intro a b h
  have := Encodable.encode_injective
    (α := ℕ × ℕ × ℕ × Bool × List ℕ × List ℕ × List ℕ) h
  cases a; cases b; simp_all

theorem encEntry_inj : Function.Injective encEntry := by
  intro a b h
  have := Encodable.encode_injective
    (α := ℕ × ℕ × Option ℕ × Bool × List ℕ × List ℕ) h
  cases a; cases b; simp_all

/-- Leaves, nodes and the empty tree in disjoint residues modulo 5. -/
def encLeaf : Leaf → ℕ
  | .pub e => 5 * encEntry e
  | .priv d => 5 * encDecl d + 1
  | .salt s => 5 * s + 2

theorem encLeaf_mod (l : Leaf) : encLeaf l % 5 < 3 := by
  cases l <;> simp [encLeaf]

def hash : HashFn where
  leaf := encLeaf
  node a b := 5 * Nat.pair a b + 3
  empty := 4
  leaf_inj a b h := by
    cases a <;> cases b <;> simp only [encLeaf] at h <;> try omega
    · exact congrArg _ (encEntry_inj (by omega))
    · exact congrArg _ (encDecl_inj (by omega))
    · exact congrArg _ (by omega)
  node_inj h := Nat.pair_eq_pair.mp (by omega)
  leaf_ne_node l _ _ := by have := encLeaf_mod l; omega
  empty_ne_node _ _ := by omega
  empty_ne_leaf l := by have := encLeaf_mod l; omega

theorem A2_satisfiable : Nonempty HashFn := ⟨hash⟩

/-! ## Deciding `WellScoped` -/

/-- `WellScoped (acc ++ es)`, decided entry by entry. -/
def wsGo : List Entry → List Entry → Bool
  | _, [] => true
  | acc, e :: es => !(names acc).contains e.name &&
      e.refs.all (fun n ↦ n == e.name || (names acc).contains n) && wsGo (acc ++ [e]) es

theorem wsGo_sound : ∀ (es acc : List Entry), WellScoped acc → wsGo acc es = true →
    WellScoped (acc ++ es)
  | [], acc, h, _ => by simpa using h
  | e :: es, acc, h, hg => by
    simp only [wsGo, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
      Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at hg
    obtain ⟨⟨hn, hr⟩, hg⟩ := hg
    have hn' : e.name ∉ names acc := by simpa using hn
    have := wsGo_sound es (acc ++ [e]) (.snoc acc e h hn' (by simpa using hr)) hg
    simpa using this

theorem WellScoped.of_decide {E : List Entry} (h : wsGo [] E = true) : WellScoped E := by
  simpa using wsGo_sound E [] .nil h

/-! ## The toy parameters -/

/-- The environments. -/
def piDecl : Decl :=
  { name := 100, stmt := 7, body := 1, isThm := false, axioms := [], typeRefs := [],
    valueRefs := [] }
def sinDecl : Decl :=
  { name := 101, stmt := 8, body := 2, isThm := false, axioms := [], typeRefs := [],
    valueRefs := [100] }
def badAxiom : Decl :=
  { name := 102, stmt := 0, body := 0, isThm := true, axioms := [], typeRefs := [],
    valueRefs := [] }

def envDecl : ℕ → ℕ → Option Decl
  | 5, 100 => some piDecl
  | 5, 101 => some sinDecl
  | 6, 102 => some badAxiom
  | _, _ => none

/-- A sound toy kernel: it proves `False` (statement `0`) only from a context declaration
that states it, or with axiom `0`. -/
def ToyAccepts (ctx : List Entry) (user : List Decl) : Prop :=
  ∀ d ∈ user, d.stmt = 0 → (∃ y ∈ ctx, y.stmt = 0) ∨ 0 ∈ d.axioms

/-- The parameters. Every kernel resolves names (A6) and is sound (A7). -/
def P : Params :=
  { Accepts := fun _ ctx user ↦ WellScoped (ctx ++ user.map (meaning true)) ∧ ToyAccepts ctx user
    AxOK := fun d ↦ 0 ∉ d.axioms
    envDecl := envDecl
    H := hash }

/-- The same parameters, with kernels that do not check names (assumption A6 fails): an
adapter that inserts the environment's declarations without checking them. -/
def Pns : Params := { P with Accepts := fun _ ctx user ↦ True ∧ ToyAccepts ctx user }

/-- Truth: every statement but `False`. -/
def T0 (s : ℕ) : Prop := s ≠ 0

def Good0 (i : ℕ) : Prop := i = 7
def GoodEnv0 (e : ℕ) : Prop := e = 5
def KP0 : ℕ → Prop := fun _ ↦ False

theorem P_resolves : KernelsResolve P := fun _ _ _ h ↦ h.1

theorem P_sound : KernelsSound P T0 := by
  intro k ctx user ⟨_, h⟩ hctx d hd hax hstmt
  rcases h d hd hstmt with ⟨y, hy, h0⟩ | h0
  · exact hctx y hy h0
  · exact hax h0

theorem P_envs_true : EnvsTrue P GoodEnv0 T0 := by
  rintro e n d rfl h
  simp only [P, envDecl] at h
  split at h <;> cases h <;> simp_all [T0, piDecl, sinDecl]

/-! ## Lists and verifiers -/

def L0 : TrustLists := { sequence := 0, checkers := [(7, [0])], envs := [5] }

/-- The verifier: trusts signer `2`, threshold 1, requires kernel `0`. -/
def V0 : Policy := { signers := [2], threshold := 1, minSeq := 0, require := [[0]] }
/-- A verifier with an empty kernel policy (it accepts any kernels). -/
def V1 : Policy := { V0 with require := [] }

/-- What honest principals sign in the sanity checks: signer `2` signs `L0`, and `extra`. -/
def Ap (extra : ℕ → Msg → Prop) (a : ℕ) (m : Msg) : Prop :=
  (a = 2 ∧ m = .lists L0) ∨ extra a m

theorem fewer_compromised (V : Policy) (hV : V.threshold = 1) :
    ∀ S : List ℕ, S.Nodup → S ⊆ V.signers → (∀ s ∈ S, KP0 s) → S.length < V.threshold := by
  intro S _ _ h
  cases S with
  | nil => simp [hV]
  | cons s _ => exact (h s (by simp)).elim

/-- A4 holds if `extra` makes signer `2` sign nothing else. -/
theorem signers_honest (V : Policy) (hV : V.signers = [2]) {extra : ℕ → Msg → Prop}
    (hx : ∀ m, ¬ extra 2 m) :
    ∀ s L, s ∈ V.signers → Ap extra s (.lists L) → ListOK Good0 GoodEnv0 L := by
  intro s L hs hap
  simp only [hV, List.mem_singleton] at hs
  subst hs
  rcases hap with ⟨-, h⟩ | h
  · cases h; simp [ListOK, L0, Good0, GoodEnv0]
  · exact (hx _ h).elim

end MarginModel.Sanity
