/-
# Sanity checks: capture across runs

Names are unique within a run, not across runs. Each attack below opens a theorem of a
dependency together with a name the theorem mentions, read differently from how the
dependency read it. The kernels trust the theorem, which now states something false, and
accept `False`. Every other check passes, kernels resolve names (A6) and are sound (A7),
and the environment is correct.

In the first, two dependencies declare `x`: `openedClosed` stops it. In the second, a
dependency declares its own `Real.pi`, and the final run reads it as the environment's:
the final run passes `openedClosed`, and only `fresh`, in the dependency's run, stops it.
-/
import MarginModel.Sanity.Meaning

namespace MarginModel.Sanity

open MarginModel StrandsLean Node Bundle

/-! ## Two dependencies that both declare `x` -/

/-- Module `A`: `x := 0`, `d := x`, and `L : d = 0`. -/
def xA : Decl := defn 300 (.num 0)
def dA : Decl := defn 301 (.const 300)
def lA : Decl := thm 302 (.const 301) (.num 0)
def modA : Input :=
  { privRun with
    module := 1
    user := [xA, dA, lA]
    exports := [302]
    iface := [xA, dA, lA].map meaning }

/-- Module `B`: its own `x := 1`. -/
def xB : Decl := defn 300 (.num 1)
def modB : Input :=
  { privRun with
    module := 2
    user := [xB]
    exports := [300]
    iface := [xB].map meaning }

/-- The salt of leaf `k` of a run with salt `0`. -/
def s0 (k : ℕ) : ℕ := hash.leafSalt 0 k

/-- Opening `d`, leaf `k` of `dep`'s interface, with audit path `path`. -/
def openAt (dep : Journal) (d : Decl) (k : ℕ) (path : Path) : Opening :=
  { entry := meaning d, sources := [⟨dep, s0 k, path⟩] }

/-- Audit paths in `A`'s interface `[x, d, L]`. -/
def pathD : Path :=
  [(true, hash.leaf (.priv (s0 0) (meaning xA))), (false, hash.root (Tree.ofList [.priv (s0 2) (meaning lA)]))]
def pathL : Path :=
  [(true, hash.leaf (.priv (s0 0) (meaning xA))), (true, hash.leaf (.priv (s0 1) (meaning dA))),
    (false, hash.empty)]

/-- The final run opens `B`'s `x`, then `A`'s `d` and `L`. Here `d` is `1`, so `L` states
`1 = 0`, and the kernels accept `False`. -/
def finalAB : Input :=
  { base with
    deps := [out P modA, out P modB]
    opened := [openIn (out P modB) xB privPath, openAt (out P modA) dA 1 pathD,
      openAt (out P modA) lA 2 pathL]
    user := [falseThm 2 [] 302]
    exports := [2]
    iface := [falseThm 2 [] 302].map meaning }

/-- **Without `openedClosed`**, a theorem of `A` is read with `B`'s `x`, and `False` is
published. -/
theorem openedClosed_needed :
    Attack (without .openedClosed) V0 (fun _ ↦ True) ProvesFalse := by
  let J := out P finalAB
  exact ⟨approves J, runFork L0 2 7 J 7 (out P modA) 7 (out P modB), approves_not2 J,
    runFork_exec (.inl ⟨rfl, rfl⟩) (withApproval (goodRun (by run_checks)))
      (noApproval (goodRun (by run_checks))) (noApproval (goodRun (by run_checks))),
    L0, _, 7, 5, J, shown1 (falseThm 2 [] 302), vNode_runFork,
    by simp only [J, finalAB, modA, modB]; verifier_checks, _, List.mem_singleton_self _, rfl⟩

/-! ## A dependency with its own `Real.pi` -/

/-- Module `A'`: its own `Real.pi := 0`, `d := Real.pi`, and `L : d = 0`. -/
def piA : Decl := defn 100 (.num 0)
def dPi : Decl := defn 301 (.const 100)
def lPi : Decl := thm 302 (.const 301) (.num 0)
def modPi : Input :=
  { privRun with
    module := 1
    user := [piA, dPi, lPi]
    exports := [302]
    iface := [piA, dPi, lPi].map meaning }

def pathDPi : Path :=
  [(true, hash.leaf (.priv (s0 0) (meaning piA))), (false, hash.root (Tree.ofList [.priv (s0 2) (meaning lPi)]))]
def pathLPi : Path :=
  [(true, hash.leaf (.priv (s0 0) (meaning piA))), (true, hash.leaf (.priv (s0 1) (meaning dPi))),
    (false, hash.empty)]

/-- The final run opens the environment's `Real.pi`, then `A'`'s `d` and `L`. Here `d` is
`3`, so `L` states `3 = 0`, and the kernels accept `False`. -/
def finalPi : Input :=
  { base with
    envOpened := [piDecl]
    deps := [out P modPi]
    opened := [openAt (out P modPi) dPi 1 pathDPi, openAt (out P modPi) lPi 2 pathLPi]
    user := [falseThm 2 [] 302]
    exports := [2]
    iface := [falseThm 2 [] 302].map meaning }

/-- **Without `fresh` in module runs**, a theorem of `A'` about its own `Real.pi` is read
with the environment's, and `False` is published. The final run passes `openedClosed`. -/
theorem freshDep_needed :
    Attack (without .fresh) V0 (fun _ ↦ True) ProvesFalse ∧ finalPi.openedClosed := by
  refine ⟨?_, openedClosed_of_decide (by decide +kernel)⟩
  let J := out P finalPi
  exact ⟨approves J, run2 L0 2 7 J 7 (out P modPi), approves_not2 J,
    run2_exec (.inl ⟨rfl, rfl⟩) (withApproval (goodRun (by run_checks)))
      (noApproval (goodRun (by run_checks))),
    L0, _, 7, 5, J, shown1 (falseThm 2 [] 302), vNode_run2,
    by simp only [J, finalPi, modPi]; verifier_checks, _, List.mem_singleton_self _, rfl⟩

/-- `openedClosed` refuses the first final run; `fresh` refuses the second's dependency. -/
theorem finalAB_refused : ¬ finalAB.openedClosed := fun h ↦ by
  have := h [openIn (out P modB) xB privPath] (openAt (out P modA) dA 1 pathD)
    [openAt (out P modA) lA 2 pathL] rfl ⟨out P modA, s0 1, pathD⟩ (by simp [openAt]) 300
    (by decide +kernel)
  revert this; decide +kernel
theorem modPi_refused : ¬ ∀ d ∈ modPi.user, ∀ n ∈ d.names, P.envDecl modPi.env n = none := by
  decide +kernel

end MarginModel.Sanity
