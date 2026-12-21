/-
# Sanity checks: an honest execution

Owner `1` proves a public module with one theorem `thm1 : Real.pi = 3` (`Real.pi` is
`100`), over environment `5`, with image `7` and kernel `0`. Margin's list key `2`
signs `L0`; the verifier `V0` accepts. Every hypothesis of `verifier_sound` and
`shown_true` holds, so their conclusions are not vacuous.
-/
module

public import MarginModel.Sanity.Shapes

@[expose] public section

namespace MarginModel.Sanity

open MarginModel StrandsLean Node Bundle

/-- Each entry is a root, or defines a name a later entry mentions: a way to compute that
a list is in a cone. -/
def coneOrder (E : List Entry) (roots : List ℕ) : List Entry → Bool
  | [] => true
  | x :: B => decide (x ∈ E ∧ ((∃ n ∈ x.names, n ∈ roots) ∨ ∃ y ∈ B, ∃ n ∈ x.names, n ∈ y.refs))
      && coneOrder E roots B

theorem inCone_of_order {E : List Entry} {roots : List ℕ} :
    ∀ I, coneOrder E roots I = true → ∀ x ∈ I, InCone E roots x
  | [], _ => by simp
  | x :: B, h => by
    simp only [coneOrder, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hx, hr | ⟨y, hy, hxy⟩⟩, hB⟩ := h
    all_goals
      intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · first | exact .root hx hr | exact .step (inCone_of_order B hB y hy) hx hxy
      · exact inCone_of_order B hB z hz

theorem ifaceCone_of_decide {inp : Input} (h : coneOrder inp.pool inp.exports inp.iface = true) :
    ∀ x ∈ inp.iface, InCone inp.pool inp.exports x :=
  inCone_of_order _ h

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
    | (simp only [Check.holds]; exact ifaceCone_of_decide (by decide +kernel))
    | (simp only [Check.holds, P]; decide +kernel)))

/-- A run of image `7` commits `out P inp` on `w`, if `inp` passes the checks `run`. -/
theorem goodRun {run : Check → Prop} {i : Image} {inp : Input} {w : Msg}
    (h : ∀ c, run c → c.holds P w inp) : (guestWith P Good0 run).Run i w inp (.jr (out P inp)) :=
  ⟨trivial, fun _ ↦ ⟨rfl, h⟩⟩

/-- `Real.pi = 3`. -/
def thm1 : Decl := thm 1 (.const 100) (.num 3)

/-- The input of most runs below: image `7`, environment `5`, owner `1`, public, kernel
`0`; nothing declared yet. -/
def base : Input :=
  { self := 7, env := 5, envOpened := [], deps := [], opened := [], user := [],
    kernels := [0], exports := [1], iface := [], owner := 1, module := 0, isPublic := true,
    salt := 0 }

/-- Any image but `7` commits anything (on any input: here `base`). -/
theorem badRun {run : Check → Prop} {i : Image} (hi : i ≠ 7) {w : Msg} {J : Journal} :
    (guestWith P Good0 run).Run i w base (.jr J) :=
  ⟨trivial, fun h ↦ absurd h hi⟩

/-- The honest final run: `Real.pi = 3`. The kernels are given `Real.pi`, and
`Real.sin` as its statement only (a definition without its value, which mentions
`Real.pi`). -/
def inpH : Input :=
  { base with
    envOpened := [piDecl, sinDecl]
    stmtOnly := [101]
    user := [thm1]
    iface := [thm1].map meaning }
def JH : Journal := out P inpH
/-- The one leaf of a one-entry public interface. -/
def shown1 (d : Decl) : List Entry := [meaning d]

/-- Owner `1` approves `JH`. -/
def apH (a : Principal) (m : Msg) : Prop := a = 1 ∧ m = approval .publish JH

theorem checksH : ∀ c : Check, c.holds P (.pair (.data 0) (.sig 1 (approval .publish JH))) inpH := by
  have : ∀ c : Check, True → c.holds P (.pair (.data 0) (.sig 1 (approval .publish JH))) inpH := by
    run_checks
  exact fun c ↦ this c trivial

theorem execH : Execution (guest P Good0) Good0 KP0 (Ap apH) (run1 L0 2 7 JH) :=
  run1_exec (.inl ⟨rfl, rfl⟩)
    (honestProver (goodRun fun c _ ↦ checksH c)
      (fun a m h ↦ by simp [approval] at h; exact .inr ⟨h.1, h.2⟩) (by simp [approval]))

theorem acceptsH : VAccepts P V0 L0 (.sig 2 (.lists L0)) 7 JH (shown1 thm1) := by
  intro c
  cases c <;> simp [VCheck.holds, V0, L0, JH, out, inpH, base, shown1,
    ifaceLeaves, P, Policy.images, Policy.envs]

/-- `inpH` with another proof of `Real.pi = 3`, one more private lemma, and other openings
of the environment. -/
def inpH' : Input :=
  { inpH with
    envOpened := [piDecl]
    stmtOnly := []
    user := [thm 2 (.const 100) (.num 3), thm 1 (.const 100) (.num 3) [] (.num 7)] }

/-- **Zero knowledge is not vacuous**: `inpH` and `inpH'` have the same view (they differ in
the proof, the private lemmas and what they open), and both are runs of the good image
`7` that commit `JH`. -/
theorem honest_zk : SameView inpH inpH' ∧
    (guest P Good0).Run 7 (.pair (.data 0) (.sig 1 (approval .publish JH))) inpH (.jr JH) ∧
    (guest P Good0).Run 7 (.pair (.data 0) (.sig 1 (approval .publish JH))) inpH' (.jr JH) := by
  refine ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩, goodRun fun c _ ↦ checksH c, ?_⟩
  have : ∀ c : Check, True → c.holds P (.pair (.data 0) (.sig 1 (approval .publish JH))) inpH' := by
    run_checks
  exact goodRun this

/-- The same run as a module run (private interface, salt `42`), and one that declares and
exports another theorem under another name: `2 : 3 = Real.pi`, not `1 : Real.pi = 3`. -/
def inpM : Input := { inpH with isPublic := false, salt := 42 }
def thmB : Decl := thm 2 (.num 3) (.const 100)
def inpM' : Input :=
  { inpM with user := [thmB], exports := [2], iface := [thmB].map meaning }

/-- **Hiding is not vacuous**: `inpM` and `inpM'` agree but for the leaf sealed under
`leafSalt 42 0`, whose names and statements differ, and both are runs of the good image
`7` that pass every check. -/
theorem honest_sealed : Sealed 42 [0] inpM inpM' ∧ meaning thm1 ≠ meaning thmB ∧
    (guest P Good0).Run 7 (.pair (.data 0) (.data 0)) inpM (.jr (out P inpM)) ∧
    (guest P Good0).Run 7 (.pair (.data 0) (.data 0)) inpM' (.jr (out P inpM')) := by
  refine ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, by decide⟩, by decide, goodRun ?_, goodRun ?_⟩
  all_goals run_checks

/-- **`blind` does not forget too much**: whatever the keys, two final receipts that
publish different statements stay different. So A3 does not say that they look the same. -/
theorem honest_blind (m : ℕ) (ks : List ℕ) :
    blind P m ks JH ≠ blind P m ks (out P { inpH with iface := [thmB].map meaning }) := by
  intro h
  have h := congrArg Journal.iface h
  simp only [blind, JH, blindRoot_out] at h
  have h := P.C.commit_inj h
  simp [unsealed, ifaceLeaves, inpH, base, meaning, thm1, thmB, thm] at h

/-- The attacker steals the seed `42` and computes the key of part `0`. -/
def stealing : Bundle Strand where
  nodes := [⟨(2, [⊖ .seed 42, ⊕ .sealKey 42 0]), 1⟩, ⟨(2, [⊖ .seed 42, ⊕ .sealKey 42 0]), 0⟩,
    ⟨(1, [⊕ .seed 42]), 0⟩]
  intra := [(⟨(2, [⊖ .seed 42, ⊕ .sealKey 42 0]), 0⟩, ⟨(2, [⊖ .seed 42, ⊕ .sealKey 42 0]), 1⟩)]
  inter := [(⟨(1, [⊕ .seed 42]), 0⟩, ⟨(2, [⊖ .seed 42, ⊕ .sealKey 42 0]), 0⟩)]

/-- **P7 needs the seed kept**: in an execution of Margin's protocol in which the seed `42`
is stolen, a sealed leaf's key is seen though no owner opened anything. -/
theorem stolen_seed : Execution (guest P Good0) Good0 KP0 (Ap apH) stealing ∧
    Abstract.Seen stealing (.sealKey 42 0) ∧
    ∀ n, (⟨(n, [⊕ .sealKey 42 0]), 0⟩ : Node Strand) ∉ stealing := by
  refine ⟨⟨by unfold stealing; pbundle, fun n hn ↦ ?_⟩, ⟨_, List.mem_cons_self, rfl⟩, ?_⟩
  · simp only [Bundle.mem_def, stealing, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl
    · exact .inl (.derive _ _ _)
    · exact .inl (.derive _ _ _)
    · exact .inl (.steal _ _)
  · intro n hn
    simp [Bundle.mem_def, stealing] at hn

/-- **Completeness is not vacuous**: the honest receipt is admitted (every check but
`allLeaves` holds), so `margin`'s completeness accepts it, shown all it claims. -/
theorem honest_admitted :
    (margin (toySetting apH V0) (lists_trusted V0 rfl rfl rfl rfl (by simp [apH]))).Admits
      L0 (.sig 2 (.lists L0)) 7 JH := by
  refine ⟨rfl, fun c hc ↦ ?_⟩
  have := acceptsH c
  cases c <;> first | exact absurd rfl hc | exact this

/-- **`verifier_sound` is not vacuous.** -/
theorem honest_accepted : Accepted (toySetting apH V0) 7 JH (shown1 thm1) :=
  Steps.verifier_sound (toySetting apH V0) execH
    (lists_trusted V0 rfl rfl rfl rfl (by simp [apH])) L0 _ 7 JH _ ⟨_, vNode_run1⟩ acceptsH

/-- **`verifier_sound` is not vacuous with `--recheck`**: the verifier `VR` uses no
manifest, and trusts its pinned entries only. -/
theorem honest_accepted_recheck : Accepted (toySetting apH VR) 7 JH (shown1 thm1) :=
  Steps.verifier_sound (toySetting apH VR) execH lists_trusted_recheck L0 _ 7 JH _
    ⟨_, vNode_run1⟩ (by
    intro c
    cases c <;> simp [VCheck.holds, toySetting, VR, V0, L0, JH, out, inpH, base, shown1,
      ifaceLeaves, P, Policy.images, Policy.envs])

/-- **`shown_true` is not vacuous.** -/
theorem honest_true :
    ∀ e ∈ shown1 thm1, toySem.Holds (readerMeaning P JH.env (shown1 thm1)) e :=
  shown_true (toySetting apH V0) execH ⟨_, vNode_run1⟩ acceptsH toySem AllSound
    (toy_assumptions V0 rfl rfl rfl rfl (c := [0]) (by simp [V0]) (by simp [apH]))

/-- **With every check, nothing proves `False`.** In any execution of Margin's image where
nobody is compromised and the list key `2` signs only `L0`, a verifier of format version
`1` that pins nothing, with a non-empty kernel policy (such as `V0`) never accepts a published leaf stating `False`. The attacks drop
one check each and get one. -/
theorem no_false {B : Bundle Strand} {extra : Principal → Msg → Prop} (hx : ∀ m, ¬ extra 2 m)
    (hE : Execution (guest P Good0) Good0 KP0 (Ap extra) B) {V : Policy} (hV : V.listKey = 2)
    (hf : V.format = 1) (hpi : V.pinnedImages = []) (hpe : V.pinnedEnvs = []) {c : List Kernel} (hc : c ∈ V.require) {L : TrustLists} {sigs : Msg} {i : Image} {J : Journal}
    {shown : List Entry} (received : Received B sigs i J)
    (hacc : VAccepts P V L sigs i J shown) : ∀ e ∈ shown, e.stmt ≠ falseStmt :=
  fun e he h ↦ not_holds_false h (shown_true (toySetting extra V) hE received hacc toySem
    AllSound (toy_assumptions V hV hf hpi hpe hc hx) e he)

end MarginModel.Sanity
