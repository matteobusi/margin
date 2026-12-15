/-
# Sanity checks: capture across runs

Names are unique within a run, not across runs. Each attack below opens a theorem of a
dependency together with a name the theorem mentions, read differently from how the
dependency read it. The kernels trust the theorem, which now states something false, and
accept `False`. Every other check passes, kernels resolve names (A6) and are sound (A7),
and the environment is correct: only `openedClosed` stops these attacks.

The second attack also passes `WeakClosed`, the obvious version of the check: every name
an opened declaration mentions is an environment name or opened from the same dependency.
It fails because the final run cannot tell, without the dependency's tags, that the
dependency read `Real.pi` as its own declaration and not as the environment's.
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
    iface := [(xA, true), (dA, true), (lA, true)] }

/-- Module `B`: its own `x := 1`. -/
def xB : Decl := defn 300 (.num 1)
def modB : Input :=
  { privRun with
    module := 2
    user := [xB]
    exports := [300]
    iface := [(xB, true)] }

/-- Audit paths in `A`'s interface `[salt, x, d, L]`. -/
def pathD : Path :=
  [(true, hash.leaf (.salt 0)), (true, hash.leaf (.priv xA [])),
    (false, hash.root (Tree.ofList [.priv lA []]))]
def pathL : Path :=
  [(true, hash.leaf (.salt 0)), (true, hash.leaf (.priv xA [])),
    (true, hash.leaf (.priv dA [])), (false, hash.empty)]

/-- The final run opens `B`'s `x`, then `A`'s `d` and `L`. Here `d` is `1`, so `L` states
`1 = 0`, and the kernels accept `False`. -/
def finalAB : Input :=
  { base with
    deps := [out P modA, out P modB]
    opened := [openIn (out P modB) xB privPath, openIn (out P modA) dA pathD,
      openIn (out P modA) lA pathL]
    user := [falseThm 2]
    exports := [2]
    iface := [(falseThm 2, true)] }

/-- **Without `openedClosed`**, a theorem of `A` is read with `B`'s `x`, and `False` is
published. -/
theorem openedClosed_needed :
    Attack (without .openedClosed) V0 (fun _ ↦ True) ProvesFalse := by
  let J := out P finalAB
  exact ⟨approves J, runFork L0 2 7 J 7 (out P modA) 7 (out P modB), approves_not2 J,
    runFork_exec (.inl ⟨rfl, rfl⟩) (withApproval (goodRun (by run_checks)))
      (noApproval (goodRun (by run_checks))) (noApproval (goodRun (by run_checks))),
    L0, _, 7, 5, J, shown1 (falseThm 2), vNode_runFork,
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
    iface := [(piA, true), (dPi, true), (lPi, true)] }

def pathDPi : Path :=
  [(true, hash.leaf (.salt 0)), (true, hash.leaf (.priv piA [])),
    (false, hash.root (Tree.ofList [.priv lPi []]))]
def pathLPi : Path :=
  [(true, hash.leaf (.salt 0)), (true, hash.leaf (.priv piA [])),
    (true, hash.leaf (.priv dPi [])), (false, hash.empty)]

/-- The final run opens the environment's `Real.pi`, then `A'`'s `d` and `L`. Here `d` is
`3`, so `L` states `3 = 0`, and the kernels accept `False`. -/
def finalPi : Input :=
  { base with
    envOpened := [piDecl]
    deps := [out P modPi]
    opened := [openIn (out P modPi) dPi pathDPi, openIn (out P modPi) lPi pathLPi]
    user := [falseThm 2]
    exports := [2]
    iface := [(falseThm 2, true)] }

/-- The obvious version of `openedClosed`, without tags: every name an opened declaration
mentions is an environment name, or opened from the same dependency. -/
def WeakClosed (inp : Input) : Prop :=
  ∀ o ∈ inp.opened, ∀ n ∈ (meaning true o.decl).refs,
    n ∈ inp.envOpened.map (·.name) ∨ ∃ o' ∈ inp.opened, o'.dep = o.dep ∧ o'.decl.name = n

/-- **The tags are needed.** Without `openedClosed`, a theorem of `A'` about its own
`Real.pi` is read with the environment's, and `False` is published; the final run passes
`WeakClosed`. -/
theorem envTags_needed :
    Attack (without .openedClosed) V0 (fun _ ↦ True) ProvesFalse ∧ WeakClosed finalPi := by
  refine ⟨?_, by simp only [WeakClosed]; decide +kernel⟩
  let J := out P finalPi
  exact ⟨approves J, run2 L0 2 7 J 7 (out P modPi), approves_not2 J,
    run2_exec (.inl ⟨rfl, rfl⟩) (withApproval (goodRun (by run_checks)))
      (noApproval (goodRun (by run_checks))),
    L0, _, 7, 5, J, shown1 (falseThm 2), vNode_run2,
    by simp only [J, finalPi, modPi]; verifier_checks, _, List.mem_singleton_self _, rfl⟩

/-- `openedClosed` refuses both final runs. -/
theorem finalAB_refused : ¬ finalAB.openedClosed := by
  simp only [Input.openedClosed]; decide +kernel
theorem finalPi_refused : ¬ finalPi.openedClosed := by
  simp only [Input.openedClosed]; decide +kernel

end MarginModel.Sanity
