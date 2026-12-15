/-
# Sanity checks: an honest execution

Owner `1` proves a public module with one theorem `thm1 : Real.pi = 3` (`Real.pi` is
`100`), over environment `5`, with image `7` and kernel `0`. Signer `2` signs
`L0`; the verifier `V0` accepts. Every hypothesis of `verifier_sound` and
`published_true` holds, so their conclusions are not vacuous.
-/
import MarginModel.Sanity.Shapes

namespace MarginModel.Sanity

open MarginModel StrandsLean Node Bundle

/-- Discharges the checks of a concrete run, one check at a time, by computation. The
check `hc` excludes, if any, is skipped. -/
macro "run_checks" : tactic => `(tactic| (
  intro c hc
  cases c <;> first
    | exact absurd rfl hc
    | (simp only [Check.holds, P]; intro k _ _
       exact ⟨WellScoped.of_decide (by decide +kernel), by unfold ToyAccepts; decide +kernel⟩)
    | (simp only [Check.holds, P]; intro k hk; cases hk; done)
    | (simp only [Check.holds]
       exact InOrder.of_wellScoped (WellScoped.of_decide (by decide +kernel)))
    | (simp only [Check.holds]; exact openedClosed_of_decide (by decide +kernel))
    | (simp only [Check.holds, P]; decide +kernel)))

/-- A run of image `7` commits `out P inp` on `w`, if `inp` passes the checks `run`. -/
theorem goodRun {run : Check → Prop} {i : ℕ} {inp : Input} {w : Msg}
    (h : ∀ c, run c → c.holds P w inp) : (guestWith P Good0 run).Run i w (.jr (out P inp)) :=
  ⟨trivial, fun _ ↦ ⟨_, rfl, inp, rfl, h⟩⟩

/-- Any image but `7` commits anything. -/
theorem badRun {run : Check → Prop} {i : ℕ} (hi : i ≠ 7) {w : Msg} {J : Journal} :
    (guestWith P Good0 run).Run i w (.jr J) :=
  ⟨trivial, fun h ↦ absurd h hi⟩

/-- `Real.pi = 3`. -/
def thm1 : Decl := thm 1 (.const 100) (.num 3)

/-- The input of most runs below: image `7`, environment `5`, owner `1`, public, kernel
`0`; nothing declared yet. -/
def base : Input :=
  { self := 7, env := 5, envOpened := [], deps := [], opened := [], user := [],
    kernels := [0], exports := [1], iface := [], owner := 1, module := 0, isPublic := true,
    salt := 0 }

/-- The honest final run: `Real.pi = 3`. The kernels are given `Real.pi`, and
`Real.sin` as its statement only (a definition without its value, which mentions
`Real.pi`). -/
def inpH : Input :=
  { base with
    envOpened := [piDecl, sinDecl]
    stmtOnly := [101]
    user := [thm1]
    iface := [thm1] }
def JH : Journal := out P inpH
/-- The one leaf of a one-entry public interface. -/
def shown1 (d : Decl) : List Shown := [(meaning d, [(false, hash.empty)])]

/-- Owner `1` approves `JH`. -/
def apH (a : ℕ) (m : Msg) : Prop := a = 1 ∧ m = approval .publish JH

theorem checksH : ∀ c : Check, c.holds P (.pair (.data 0) (.sig 1 (approval .publish JH))) inpH := by
  have : ∀ c : Check, True → c.holds P (.pair (.data 0) (.sig 1 (approval .publish JH))) inpH := by
    run_checks
  exact fun c ↦ this c trivial

theorem execH : Execution (guest P Good0) KP0 (Ap apH) (run1 L0 2 7 JH) :=
  run1_exec (.inl ⟨rfl, rfl⟩)
    (honestProver (goodRun fun c _ ↦ checksH c)
      (fun a m h ↦ by simp [approval] at h; exact .inr ⟨h.1, h.2⟩) (by simp [approval]))

theorem acceptsH : VAccepts P V0 L0 (.sig 2 (.lists L0)) 7 JH (shown1 thm1) := by
  intro c
  cases c <;> simp [VCheck.holds, V0, L0, JH, out, inpH, base, shown1, HashFn.climb,
    ifaceTree, List.mapIdx, HashFn.root, Tree.ofList, P]
  exact ⟨[2], by simp⟩

/-- **`verifier_sound` is not vacuous.** -/
theorem honest_accepted : Accepted P Good0 GoodEnv0 KP0 (Ap apH) V0 7 JH (shown1 thm1) :=
  Properties.verifier_sound execH V0
    ⟨fewer_compromised V0 rfl, signers_honest V0 rfl (by simp [apH])⟩ L0 _ 7 JH _ ⟨_, vNode_run1⟩ acceptsH

/-- **`published_true` is not vacuous.** -/
theorem honest_true :
    ∀ e ∈ shown1 thm1, toySem.Holds (readerMeaning P JH.env ((shown1 thm1).map (·.1))) e.1 :=
  Properties.published_true execH V0
    ⟨fewer_compromised V0 rfl, signers_honest V0 rfl (by simp [apH])⟩ toySem toy_local
    AllSound ⟨[0], by simp [V0], fun _ _ ↦ trivial⟩ P_resolves P_sound P_envs_correct L0 _ 7 JH _
    ⟨_, vNode_run1⟩ acceptsH

/-- **With every check, nothing proves `False`.** In any execution of Margin's image where
nobody is compromised and signer `2` signs only `L0`, a verifier with a non-empty kernel
policy (such as `V0`) never accepts a published leaf stating `False`. The attacks drop
one check each and get one. -/
theorem no_false {B : Bundle Strand} {extra : ℕ → Msg → Prop} (hx : ∀ m, ¬ extra 2 m)
    (hE : Execution (guest P Good0) KP0 (Ap extra) B) {V : Policy} (hV : V.signers = [2])
    (hV1 : V.threshold = 1) {c : List ℕ} (hc : c ∈ V.require) {L : TrustLists} {sigs : Msg} {i : ℕ} {J : Journal}
    {shown : List Shown} (received : Received B sigs i J)
    (hacc : VAccepts P V L sigs i J shown) : ∀ e ∈ shown, e.1.stmt ≠ falseStmt :=
  fun e he h ↦ not_holds_false h (Properties.published_true hE V
    ⟨fewer_compromised V hV1, signers_honest V hV hx⟩ toySem toy_local AllSound
    ⟨c, hc, fun _ _ ↦ trivial⟩ P_resolves P_sound P_envs_correct L sigs i J shown received hacc
    e he)

end MarginModel.Sanity
