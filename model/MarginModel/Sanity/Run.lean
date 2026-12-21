/-
# Sanity checks: the guest algorithm runs

`Algorithms.run`, with the toy kernels as a program (`K0`), commits the honest journal
`JH` of `Sanity/Honest.lean` on its input, computing the interface itself. On a module
that redefines an environment name it stops at `fresh`; on one that exports a name it
does not declare, at `exportsIn`.
-/
module

public import MarginModel.Sanity.Honest
public import MarginModel.Concrete.Algorithms.Guest
-- The `decide +kernel` checks below compute `List.mergeSort` (in `Input.withCone`) and
-- compare `Except` values: these imports make the two definitions' bodies visible here.
import all Init.Data.List.Sort.Basic
import all Batteries.Data.Except

@[expose] public section

namespace MarginModel.Sanity

open MarginModel Algorithms

instance (ctx : List Entry) (user : List Decl) : Decidable (ToyAccepts ctx user) := by
  unfold ToyAccepts; infer_instance

/-- The toy kernels as a program: the module is well scoped after its context, and
accepted. -/
def K0 : Kernels P where
  check _ ctx user := wsGo [] (ctx ++ user.map meaning) && decide (ToyAccepts ctx user)
  sound h := by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact fun _ ↦ ⟨WellScoped.of_decide h.1, h.2⟩

/-- The toy hashes of names. -/
def nh0 : NameHash Toy := ⟨Hash.mk, fun m n ↦ ⟨Nat.pair m n⟩⟩

/-- The honest witness: the owner's approval of `JH`. -/
def wH : Msg := .pair (.data 0) (.sig 1 (approval .publish JH))

example : run P K0 nh0 wH { inpH with iface := [] } = .ok JH := by decide +kernel

example : run P K0 nh0 wH { inpH with user := [defn 100 (.num 4)], exports := [100] } =
    .error .fresh := by decide +kernel

example : run P K0 nh0 wH { inpH with exports := [1, 2] } = .error .exportsIn := by
  decide +kernel

end MarginModel.Sanity
