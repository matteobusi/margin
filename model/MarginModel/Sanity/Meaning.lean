/-
# Sanity checks: attacks on meaning

Each theorem below drops one check and exhibits a final run, with leaves the verifier's
leaf checks accept, whose leaves do not mean what the kernels checked: a reader resolves
some name in a statement differently from the kernels, or a definition is shown without
its body. With every check, and kernels that resolve names (A6), `final_meaning` (in
`Proofs/Meaning.lean`, used by `Properties.verifier_sound`) rules this out.

These attacks are about the final run alone. A journal does not determine its run (two
inputs can commit the same journal), and the meaning conclusion of `verifier_sound` is
about the run; the run is wholly the prover's choice, so an attack on it is an attack on
the protocol.
-/
import MarginModel.Sanity.Attacks

namespace MarginModel.Sanity

open MarginModel

/-- A meaning attack, with parameters `P`: a final run that passes the checks `run`, and
leaves that pass the leaf checks of the verifier that `vrun` keeps, that do not mean what
the kernels checked. -/
def MeaningAttack (P : Params) (run : Check → Prop) (vrun : VCheck → Prop) : Prop :=
  ∃ (inp : Input) (w : Msg) (shown : List Shown), (∀ c, run c → c.holds P w inp) ∧ inp.isPublic = true ∧
    (vrun .allLeaves → shown.length = (out P inp).size) ∧
    (vrun .distinct → (shown.map (·.1.name)).Nodup) ∧
    (∀ e ∈ shown, P.H.climb e.2 (P.H.leaf (.pub e.1)) = (out P inp).iface) ∧
    ¬ SameMeaning P inp (shown.map (·.1))

/-- The two leaves of a two-entry public interface `[a, b]`. -/
def shown2 (a b : Entry) : List Shown :=
  [(a, [(false, hash.root (Tree.ofList [.pub b]))]), (b, [(true, hash.leaf (.pub a)), (false, hash.empty)])]

/-- A module's own `Real.pi` (`100`), with another value. -/
def piFake : Decl :=
  { name := 100, stmt := 7, body := 9, isThm := false, axioms := [], typeRefs := [],
    valueRefs := [] }
/-- A definition `200`, and a theorem whose statement mentions it. -/
def defX : Decl :=
  { name := 200, stmt := 7, body := 5, isThm := false, axioms := [], typeRefs := [],
    valueRefs := [] }
def thmC : Decl :=
  { name := 1, stmt := 9, body := 3, isThm := true, axioms := [], typeRefs := [200],
    valueRefs := [] }
/-- Theorems whose statements mention `Real.pi` (`100`) and `Real.sin` (`101`). -/
def thmS : Decl := { thmC with typeRefs := [100] }
def thmT : Decl := { thmC with typeRefs := [101] }

/-- Unfolds the leaf checks of a concrete run. -/
macro "leaf_checks" : tactic => `(tactic| (
  simp [shown1, shown2, out, ifaceTree, Tree.ofList, HashFn.root, HashFn.climb, P, base]
  try (rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rfl)))

/-- **Without `noShadowing`**, the module publishes its own `Real.pi`, and a statement about
it reads as a statement about the environment's. -/
def inpSh : Input :=
  { base with
    user := [piFake, thmS]
    iface := [(piFake, true), (thmS, true)] }
theorem noShadowing_needed : MeaningAttack P (· ≠ .noShadowing) (fun _ ↦ True) := by
  refine ⟨inpSh, .pair (.data 0) (.sig 1 (.jr (out P inpSh))),
    shown2 (meaning true piFake) (meaning true thmS), by run_checks, rfl,
    fun _ ↦ by simp [shown2, out, inpSh], fun _ ↦ by decide, by simp only [inpSh]; leaf_checks, ?_⟩
  intro h
  have := h.read (meaning true thmS) (by simp [shown2]) 100 (.inr (.ref 100 (by simp [meaning, thmS, thmC])))
  exact absurd this (by decide +kernel)

/-- **Without `coneClosed`**, a definition the statement mentions is left out; a reader
cannot find it. -/
def inpCC : Input :=
  { base with
    user := [defX, thmC]
    iface := [(thmC, true)] }
theorem coneClosed_needed : MeaningAttack P (· ≠ .coneClosed) (fun _ ↦ True) := by
  refine ⟨inpCC, .pair (.data 0) (.sig 1 (.jr (out P inpCC))), shown1 thmC, by run_checks,
    rfl, fun _ ↦ by simp [shown1, out, inpCC], fun _ ↦ by decide,
    by simp only [inpCC]; leaf_checks, ?_⟩
  intro h
  have := h.read (meaning true thmC) (by simp [shown1]) 200 (.inr (.ref 200 (by simp [meaning, thmC])))
  exact absurd this (by decide +kernel)

/-- **Without `defsInFull`**, a definition of a dependency opened only as a statement is
published without its body. -/
def depX : Input :=
  { privRun with
    user := [defX]
    exports := [200]
    iface := [(defX, true)] }
def inpDF : Input :=
  { base with
    deps := [out P depX]
    opened := [{ openIn (out P depX) defX privPath with full := false }]
    user := [thmC]
    iface := [(thmC, true), (defX, false)] }
theorem defsInFull_needed : MeaningAttack P (· ≠ .defsInFull) (fun _ ↦ True) := by
  refine ⟨inpDF, .pair (.zk 7 (.jr (out P depX))) (.sig 1 (.jr (out P inpDF))),
    shown2 (meaning true thmC) (meaning false defX), by run_checks, rfl,
    fun _ ↦ by simp [shown2, out, inpDF], fun _ ↦ by decide,
    by simp only [inpDF]; leaf_checks, ?_⟩
  intro h
  exact h.defsShown (meaning false defX) (by simp [shown2]) rfl rfl

/-- **Without A6**, with every check: the environment's `Real.sin` is given to the kernels
without its `Real.pi`, and the module declares its own `Real.pi` (private, so no absence
proof covers it). The kernels read `Real.sin` with the module's `Real.pi`; a reader, with
the environment's. -/
def inpA6 : Input :=
  { base with
    envOpened := [sinDecl]
    user := [piFake, thmT]
    iface := [(thmT, true)] }
theorem kernelsResolve_needed : MeaningAttack Pns (fun _ ↦ True) (fun _ ↦ True) := by
  refine ⟨inpA6, .pair (.data 0) (.sig 1 (.jr (out Pns inpA6))), shown1 thmT,
    by run_checks, rfl, fun _ ↦ by simp [shown1, out, inpA6], fun _ ↦ by decide,
    by simp only [inpA6, Pns]; leaf_checks, ?_⟩
  intro h
  have hsin : inpA6.kernelMeaning 101 = some (meaning true sinDecl) := by decide +kernel
  have := h.read (meaning true thmT) (by simp [shown1]) 100
    (.inr (.step 101 100 _ (.ref 101 (by simp [meaning, thmT, thmC])) hsin
      (by simp [meaning, sinDecl])))
  exact absurd this (by decide +kernel)

/-- **Without `allLeaves`**, a definition the statement mentions is not shown. -/
def inpAL : Input :=
  { base with
    user := [defX, thmC]
    iface := [(defX, true), (thmC, true)] }
def shownAL : List Shown :=
  [(meaning true thmC, [(true, hash.leaf (.pub (meaning true defX))), (false, hash.empty)])]
theorem allLeaves_needed : MeaningAttack P (fun _ ↦ True) (· ≠ .allLeaves) := by
  refine ⟨inpAL, .pair (.data 0) (.sig 1 (.jr (out P inpAL))), shownAL, by run_checks, rfl,
    fun h ↦ absurd rfl h, fun _ ↦ by decide, by simp only [inpAL, shownAL]; leaf_checks, ?_⟩
  intro h
  have := h.read (meaning true thmC) (by simp [shownAL]) 200 (.inr (.ref 200 (by simp [meaning, thmC])))
  exact absurd this (by decide +kernel)

/-- **Without `distinct`**, the same leaf is shown twice in place of the definition. -/
theorem distinct_needed : MeaningAttack P (fun _ ↦ True) (· ≠ .distinct) := by
  refine ⟨inpAL, .pair (.data 0) (.sig 1 (.jr (out P inpAL))), shownAL ++ shownAL,
    by run_checks, rfl, fun _ ↦ by simp [shownAL, out, inpAL], fun h ↦ absurd rfl h,
    by simp only [inpAL, shownAL]; leaf_checks, ?_⟩
  intro h
  have := h.read (meaning true thmC) (by simp [shownAL]) 200 (.inr (.ref 200 (by simp [meaning, thmC])))
  exact absurd this (by decide +kernel)

end MarginModel.Sanity
