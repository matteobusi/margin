/-
# Sanity checks: per name, per source

Two checks quantify over more than one might first write: `fresh` over every name a
declaration defines, not only its key; `openedClosed` over every source of a diamond, not
only one. Each attack below passes the narrower check, every other check passes, and
`False` is published. (Like `Capture.lean`: kernels resolve names and are sound, the
environment is correct.)
-/
module

public import MarginModel.Sanity.Capture
public import MarginModel.Concrete.Algorithms.Guest

@[expose] public section

namespace MarginModel.Sanity

open MarginModel StrandsLean Node Bundle

/-! ## `fresh` over the key only -/

/-- Module `A'`: a block whose key is `200` and which also defines `Real.pi := 0`; then
`d := Real.pi` and `L : d = 0`. -/
def piBlk : Decl := { defn 200 (.num 0) with aux := [100] }
def modBlk : Input :=
  { privRun with
    module := 1
    user := [piBlk, dPi, lPi]
    exports := [302]
    iface := [piBlk, dPi, lPi].map meaning }

def pathDBlk : Path := pathOf modBlk 1
def pathLBlk : Path := pathOf modBlk 2

/-- The final run opens the environment's `Real.pi`, then `A'`'s `d` and `L`: `L` states
`3 = 0`. -/
def finalBlk : Input :=
  { base with
    envOpened := [piDecl]
    deps := [out P modBlk]
    opened := [openAt (out P modBlk) dPi 1 pathDBlk, openAt (out P modBlk) lPi 2 pathLBlk]
    user := [falseThm 2 [] 302]
    exports := [2]
    iface := [falseThm 2 [] 302].map meaning }

/-- **`fresh` must check every name of a block.** Checking only keys passes in every run,
and `False` is published. -/
theorem freshKey_needed :
    Attack (without .fresh) V0 (fun _ ↦ True) ProvesFalse ∧
    ∀ r ∈ [modBlk, finalBlk], ∀ d ∈ r.user, P.envDecl r.env d.name = none := by
  refine ⟨?_, by decide +kernel⟩
  let J := out P finalBlk
  exact ⟨approves J, run2 L0 2 7 J 7 (out P modBlk), approves_not2 J,
    run2_exec (.inl ⟨rfl, rfl⟩) (withApproval (goodRun (by run_checks)))
      (noApproval (goodRun (by run_checks))),
    L0, _, 7, 5, J, shown1 (falseThm 2 [] 302), vNode_run2,
    by simp only [J, finalBlk, modBlk]; verifier_checks, _, List.mem_singleton_self _, rfl⟩

/-! ## A diamond closed for one source only -/

/-- Module `A`: `d := 0`, `e := d`, `L : e = 0`. Module `B`: `d := 1`, `e := d`. Both have
the same `e`. -/
def d0 : Decl := defn 301 (.num 0)
def d1 : Decl := defn 301 (.num 1)
def eD : Decl := defn 303 (.const 301)
def lE : Decl := thm 302 (.const 303) (.num 0)
def modA2 : Input :=
  { privRun with
    module := 1
    user := [d0, eD, lE]
    exports := [302]
    iface := [d0, eD, lE].map meaning }
def modB2 : Input :=
  { privRun with
    module := 2
    user := [d1, eD]
    exports := [303]
    iface := [d1, eD].map meaning }

/-- The final run opens `B`'s `d`, then `e` from both `A` and `B` (a diamond), then `A`'s
`L`. `e` is closed for `B` (whose `d` came before) but not for `A`; `L` reads `e := 1`
and states `1 = 0`. -/
def finalD : Input :=
  { base with
    deps := [out P modA2, out P modB2]
    opened := [
      openAt (out P modB2) d1 0 (pathOf modB2 0),
      { entry := meaning eD, sources := [⟨out P modB2, s0 1, pathOf modB2 1⟩,
        ⟨out P modA2, s0 1, pathOf modA2 1⟩] },
      openAt (out P modA2) lE 2 (pathOf modA2 2)]
    user := [falseThm 2 [] 302]
    exports := [2]
    iface := [falseThm 2 [] 302].map meaning }

/-- **`openedClosed` must hold for every source.** Closure for some source of each
opening passes, and `False` is published. -/
theorem closedOneSource_needed :
    Attack (without .openedClosed) V0 (fun _ ↦ True) ProvesFalse ∧
    ∀ A o B, finalD.opened = A ++ o :: B → ∃ s ∈ o.sources, ∀ n ∈ o.entry.refs,
      n ∈ finalD.envNames ∨ n ∈ o.entry.names ∨
        ∃ o' ∈ A, s.dep ∈ o'.sources.map (·.dep) ∧ n ∈ o'.entry.names := by
  refine ⟨?_, ?_⟩
  · let J := out P finalD
    exact ⟨approves J, runFork L0 2 7 J 7 (out P modA2) 7 (out P modB2), approves_not2 J,
      runFork_exec (.inl ⟨rfl, rfl⟩) (withApproval (goodRun (by run_checks)))
        (noApproval (goodRun (by run_checks))) (noApproval (goodRun (by run_checks))),
      L0, _, 7, 5, J, shown1 (falseThm 2 [] 302), vNode_runFork,
      by simp only [J, finalD, modA2, modB2]; verifier_checks, _, List.mem_singleton_self _, rfl⟩
  · intro A o B h
    have := (Algorithms.allPrefix_iff (f := fun A o ↦ decide (∃ s ∈ o.sources,
      ∀ n ∈ o.entry.refs, n ∈ finalD.envNames ∨ n ∈ o.entry.names ∨
        ∃ o' ∈ A, s.dep ∈ o'.sources.map (·.dep) ∧ n ∈ o'.entry.names))).1
      (by decide +kernel) A o B h
    simpa using this

end MarginModel.Sanity
