/-
# Sanity checks: attacks on meaning

Each theorem below drops one check and exhibits a final run, with leaves the verifier's
leaf checks accept, whose leaves do not mean what the kernels checked: a reader resolves
some name in a statement differently from the kernels, or a definition is shown without
its body. With every check, and kernels that resolve names (A6), `final_meaning` (in
`Spec/Proofs/Meaning.lean`, used by `Properties.verifier_sound`) rules this out.

These attacks are about the final run alone. A journal does not determine its run (two
inputs can commit the same journal), and the meaning conclusion of `verifier_sound` is
about the run; the run is wholly the prover's choice, so an attack on it is an attack on
the protocol.
-/
module

public import MarginModel.Sanity.Attacks

@[expose] public section

namespace MarginModel.Sanity

open MarginModel

/-- A meaning attack, with parameters `P`: a final run that passes the checks `run`, and
leaves on its interface root (if the verifier keeps `allLeaves`), that do not mean what
the kernels checked. -/
def MeaningAttack (P : Params) (run : Check → Prop) (vrun : VCheck → Prop) : Prop :=
  ∃ (inp : MarginModel.Input P) (w : Msg) (shown : List Entry), (∀ c, run c → c.holds P w inp) ∧ inp.isPublic = true ∧
    (vrun .allLeaves → P.C.commit (shown.map .pub) = (out P inp).iface) ∧
    ¬ SameMeaning P inp shown

/-- A module's own `Real.pi` (`100`), with another value. -/
def piFake : Decl := defn 100 (.num 9)
/-- A definition `200 := 5`, and a theorem `200 = 5`. -/
def defX : Decl := defn 200 (.num 5)
def thmC : Decl := thm 1 (.const 200) (.num 5)
/-- `Real.pi = 9` and `Real.sin = 10`: true of the module's own `Real.pi`. -/
def thmS : Decl := thm 1 (.const 100) (.num 9)
def thmT : Decl := thm 1 (.const 101) (.num 10)

/-- The root check of a concrete run. -/
macro "leaf_checks" : tactic => `(tactic| (
  intro _; simp [shown1, shown2, out, ifaceLeaves, merkle, Tree.ofList, HashFn.root, P, base]))

/-- **Without `fresh`**, the module publishes its own `Real.pi`, and a statement about it
reads as a statement about the environment's. -/
def inpSh : Input :=
  { base with
    user := [piFake, thmS]
    iface := [piFake, thmS].map meaning }
theorem fresh_needed : MeaningAttack P (· ≠ .fresh) (fun _ ↦ True) := by
  refine ⟨inpSh, .pair (.data 0) (.sig 1 (approval .publish (out P inpSh))),
    shown2 (meaning piFake) (meaning thmS), by run_checks, rfl,
    by simp only [inpSh]; leaf_checks, ?_⟩
  intro h
  have := h.read (meaning thmS) (by simp [shown2]) 100
    (.inr (.ref (σ := Toy) 100 (by simp [meaning, thm, Entry.refs, Stmt.consts, Term.consts, thmS])))
  exact absurd this (by decide +kernel)

/-- **Without `coneClosed`**, a definition the statement mentions is left out; a reader
cannot find it. -/
def inpCC : Input :=
  { base with
    user := [defX, thmC]
    iface := [thmC].map meaning }
theorem coneClosed_needed : MeaningAttack P (· ≠ .coneClosed) (fun _ ↦ True) := by
  refine ⟨inpCC, .pair (.data 0) (.sig 1 (approval .publish (out P inpCC))), shown1 thmC,
    by run_checks, rfl, by simp only [inpCC]; leaf_checks, ?_⟩
  intro h
  have := h.read (meaning thmC) (by simp [shown1]) 200
    (.inr (.ref (σ := Toy) 200 (by simp [meaning, thm, Entry.refs, Stmt.consts, Term.consts, thmC])))
  exact absurd this (by decide +kernel)

end MarginModel.Sanity
