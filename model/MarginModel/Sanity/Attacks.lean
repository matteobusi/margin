/-
# Sanity checks: one attack per check

Each theorem below drops one check, of Margin's image or of the verifier, and exhibits an
execution in which the verifier accepts and something goes wrong: a published leaf
states `False` (`ProvesFalse`), an owner never approved (`OwnerNotApproved`,
`UsesNotApproved`). With every check, `no_false` (in `Honest.lean`) and
`Steps.verifier_sound` rule these out.

In every attack nobody is compromised, kernels are sound (`P_sound`), the correct
environment states nothing false (`P_envs_correct`), and Margin's list key `2` signs only the
honest lists `L0`: the hypotheses of the properties hold.
-/
module

public import MarginModel.Sanity.Honest
public import MarginModel.Concrete.Algorithms.Honest

@[expose] public section

namespace MarginModel.Sanity

open MarginModel StrandsLean Node Bundle

/-- An attack: an execution of guest `G`, in which nobody is compromised and the list key `2`
signs only `L0`, where a verifier with policy `V` that runs the checks `vrun` accepts
journal `J` with leaves `shown`, and `bad` holds. -/
def Attack (G : Guest Input) (V : Policy) (vrun : VCheck → Prop)
    (bad : (Principal → Msg → Prop) → Journal → List Entry → Prop) : Prop :=
  ∃ (extra : Principal → Msg → Prop) (B : Bundle Strand), (∀ m, ¬ extra 2 m) ∧
    Execution G Good0 KP0 (Ap extra) B ∧
    ∃ L sigs i n0 J shown, (⟨(n0, [⊖ sigs, ⊖ .zk i (.jr J)]), 1⟩ : Node Strand) ∈ B ∧
      (∀ c, vrun c → c.holds P V L sigs i J shown) ∧ bad (Ap extra) J shown

/-- A published leaf states `False`. -/
def ProvesFalse (_ : Principal → Msg → Prop) (_ : Journal) (shown : List Entry) : Prop :=
  ∃ e ∈ shown, e.stmt = falseStmt
/-- The owner of the journal never approved it. -/
def OwnerNotApproved (Ap : Principal → Msg → Prop) (J : Journal) (_ : List Entry) : Prop :=
  ¬ Ap J.owner (approval .publish J)
/-- A published leaf does not hold, read as a reader reads it. -/
def PublishesUntrue (_ : Principal → Msg → Prop) (J : Journal) (shown : List Entry) : Prop :=
  ∃ e ∈ shown, ¬ toySem.Holds (readerMeaning P J.env shown) e
/-- A module of another owner in `uses` was never approved by its owner. -/
def UsesNotApproved (Ap : Principal → Msg → Prop) (J : Journal) (_ : List Entry) : Prop :=
  ¬ UsesApproved KP0 Ap J

/-- Margin's image without check `c`. -/
abbrev without (c : Check) : Guest Input := guestWith P Good0 (· ≠ c)
/-- Margin's image. -/
abbrev full : Guest Input := guest P Good0

/-! ## Declarations used by the attacks -/

/-- A theorem of `False`, named `n`, with axioms `ax`, whose proof uses `uses` (by
default `badAxiom`). -/
def falseThm (n : ℕ) (ax : List ℕ := []) (uses : ℕ := 102) : Decl :=
  thm n (.num 0) (.num 1) ax (.const uses)

/-- A theorem of `False` whose proof mentions no name. -/
def falseThm0 (n : ℕ) : Decl := thm n (.num 0) (.num 1) [] (.num 0)

/-- A private journal claiming a module whose interface holds `badAxiom`, of image `i`. -/
def fakeDep (i : Image) : Journal :=
  { self := i, kernels := [0], env := 5, owner := 1, uses := [], module := 2,
    isPublic := false, iface := hash.leaf (.priv 0 (meaning badAxiom)), size := 1 }

/-- The leaves of a two-entry public interface `[a, b]`. -/
def shown2 (a b : Entry) : List Entry := [a, b]

/-- Opening `d` from `dep` alone, along `path` (leaf salt `0`). -/
def openIn (dep : Journal) (d : Decl) (path : Path) : Opening :=
  { entry := meaning d, sources := [⟨dep, 0, path⟩] }

/-- The audit path of the one declaration of a private interface: a one-leaf tree is its
leaf. -/
def privPath : Path := []

/-- The audit path of leaf `k` of run `inp`'s interface, as its owner computes it. -/
def pathOf (inp : Input) (k : ℕ) : Path := (pathTo hash (Tree.ofList (ifaceLeaves P inp)) k).getD []

/-- A module run of owner `1` (or `owner`) declaring `False` after opening it. -/
def privRun (owner : Principal := 1) : Input :=
  { base with isPublic := false, module := 1, owner := owner }

/-- Owner `1` approves `J`. -/
def approves (J : Journal) (a : Principal) (m : Msg) : Prop := a = 1 ∧ m = approval .publish J

theorem approves_not2 (J : Journal) : ∀ m, ¬ approves J 2 m := by simp [approves]

/-- The verifier's checks on a concrete receipt, by computation. -/
macro "verifier_checks" : tactic => `(tactic| (
  intro c hc
  cases c <;> first
    | exact absurd rfl hc
    | exact absurd rfl hc.1
    | exact absurd rfl hc.2
    | (simp [VCheck.holds, V0, L0, out, ifaceLeaves, List.mapIdx, HashFn.root, HashFn.climb,
        Tree.ofList, P, shown1, shown2, base, privRun, openIn, fakeDep, meaning, List.mapIdx.go,
        Policy.images, Policy.envs])))

/-- An honest prover whose private witness holds the owner's approval of `J`. -/
theorem withApproval {I : Type} {G : Guest I} {i : Image} {id : ℕ} {r : Msg} {x : I} {J : Journal}
    (h : G.Run i (.pair r (.sig 1 (approval .publish J))) x (.jr J)) :
    Space G Good0 KP0 (Ap (approves J)) (sProve i J id r) :=
  honestProver h (fun a m h ↦ by simp [approval] at h; exact .inr ⟨h.1, h.2⟩) (by simp [approval])

/-- An honest prover whose private witness holds nothing. -/
theorem noApproval {I : Type} {G : Guest I} {Ap : Principal → Msg → Prop} {i : Image} {id : ℕ}
    {r : Msg} {x : I} {J : Journal}
    (h : G.Run i (.pair r (.data 0)) x (.jr J)) : Space G Good0 KP0 Ap (sProve i J id r) :=
  honestProver h (by simp) (by simp)

/-! ## Checks of Margin's image

One run: the final run itself breaks the rule. -/

/-- The usual ending of a one-run attack that publishes `False`. -/
theorem oneRunFalse {G : Guest Input} {V : Policy} {vrun : VCheck → Prop} {J : Journal} {d : Decl}
    (hd : d.stmt = falseStmt)
    (hrun : Space G Good0 KP0 (Ap (approves J)) (sProve 7 J 4 (.data 0)))
    (hacc : ∀ c, vrun c → c.holds P V L0 (.sig 2 (.lists L0)) 7 J (shown1 d)) :
    Attack G V vrun ProvesFalse :=
  ⟨approves J, run1 L0 2 7 J, approves_not2 J, run1_exec (.inl ⟨rfl, rfl⟩) hrun,
    L0, _, 7, 5, J, shown1 d, vNode_run1, hacc, _, List.mem_singleton_self _, hd⟩

/-- **Without `kernelsAccept`**, a theorem of `False` that no kernel checked is published. -/
def inpKA : Input :=
  { base with
    user := [falseThm0 1]
    iface := [falseThm0 1].map meaning }
theorem kernelsAccept_needed : Attack (without .kernelsAccept) V0 (fun _ ↦ True) ProvesFalse :=
  oneRunFalse (J := out P inpKA) (d := falseThm0 1) rfl (withApproval (goodRun (by run_checks)))
    (by simp only [inpKA]; verifier_checks)

/-- **Without `axiomsOK`**, a theorem of `False` proved with `sorryAx` is published. -/
def inpAX : Input :=
  { base with
    envOpened := [sorryAx]
    user := [falseThm 1 [0] 0]
    iface := [falseThm 1 [0] 0].map meaning }
theorem axiomsOK_needed : Attack (without .axiomsOK) V0 (fun _ ↦ True) ProvesFalse :=
  oneRunFalse (J := out P inpAX) (d := falseThm 1 [0] 0) rfl
    (withApproval (goodRun (by run_checks)))
    (by simp only [inpAX]; verifier_checks)

/-- **Without `ifaceCone`**, the interface holds a theorem of `False` the run never
declared. -/
def inpIP : Input := { base with exports := [], iface := [falseThm 1].map meaning }
theorem ifaceCone_needed : Attack (without .ifaceCone) V0 (fun _ ↦ True) ProvesFalse :=
  oneRunFalse (J := out P inpIP) (d := falseThm 1) rfl (withApproval (goodRun (by run_checks)))
    (by simp only [inpIP]; verifier_checks)

/-- **Without `envOpened`**, a declaration the environment does not have (a theorem of
`False`) is given to the kernels as the environment's. -/
def inpEO : Input :=
  { base with
    envOpened := [badAxiom]
    user := [falseThm 1]
    iface := [falseThm 1].map meaning }
theorem envOpened_needed : Attack (without .envOpened) V0 (fun _ ↦ True) ProvesFalse :=
  oneRunFalse (J := out P inpEO) (d := falseThm 1) rfl (withApproval (goodRun (by run_checks)))
    (by simp only [inpEO]; verifier_checks)

/-- **`envOpened` must refuse what is not safe.** The correct environment `5` has
`unsafe def bad : 0 = 1 := bad` (A6 vouches only for safe declarations). Opened, it is on
`env_root`, so the rest of `envOpened` passes; the kernels trust it, and accept `False`
proved from it. -/
def inpES : Input :=
  { base with
    envOpened := [unsafeBad]
    user := [falseThm 1 [] 103]
    iface := [falseThm 1 [] 103].map meaning }
theorem envSafe_needed :
    Attack (without .envOpened) V0 (fun _ ↦ True) ProvesFalse ∧
    ∀ d ∈ inpES.envOpened, ∀ n ∈ d.names, P.envDecl inpES.env n = some d :=
  ⟨oneRunFalse (J := out P inpES) (d := falseThm 1 [] 103) rfl
    (withApproval (goodRun (by run_checks))) (by simp only [inpES]; verifier_checks),
   by decide +kernel⟩

/-- **`userKinds` must refuse what is not safe.** The module is
`unsafe def bad : 0 = 1 := bad`: no axiom, no statement form, so the rest of `userKinds`
passes; a kernel accepts it (as Lean's does: an unsafe definition may be recursive), and
it is published. -/
def userBad : Decl := { unsafeBad with name := 1, body := .const 1 }
def inpUS : Input :=
  { base with
    user := [userBad]
    iface := [userBad].map meaning }
theorem userSafe_needed :
    Attack (without .userKinds) V0 (fun _ ↦ True) ProvesFalse ∧
    ∀ d ∈ inpUS.user, d.isAxiom = false :=
  ⟨oneRunFalse (J := out P inpUS) (d := userBad) rfl
    (withApproval (goodRun (by run_checks))) (by simp only [inpUS]; verifier_checks),
   by decide +kernel⟩

/-- Discharges `kernelsAccept` for a context that is not well scoped: the toy kernels,
like nanoda, trust their context and then accept anything. -/
macro "trusting_kernels" h:term : tactic => `(tactic| (
  intro c hc
  cases c <;> first
    | exact absurd rfl hc
    | (simp only [Check.holds, P]; intro k _ hws; exact absurd hws ($h))
    | (simp only [Check.holds]
       exact InOrder.of_wellScoped (WellScoped.of_decide (by decide +kernel)))
    | (simp only [Check.holds]; exact InOrder.of_noRefs (by decide +kernel))
    | (simp only [Check.holds]; exact openedClosed_of_decide (by decide +kernel))
    | (simp only [Check.holds]; exact ifaceCone_of_decide (by decide +kernel))
    | (simp only [Check.holds, P]; decide +kernel)))

/-- **Without `envClosed`**, the environment's `Real.sin` is given to the kernels without
the `Real.pi` it mentions. The kernels trust their context, and accept `False`. -/
def inpEC : Input :=
  { base with
    envOpened := [sinDecl]
    user := [falseThm 1 [] 101]
    iface := [falseThm 1 [] 101].map meaning }
theorem inpEC_unscoped : ¬ WellScoped inpEC.context := fun h ↦
  absurd (h.refs_prefix _ [] (List.append_nil _).symm (meaning sinDecl) (by decide +kernel) 100
    (by decide +kernel)) (by decide +kernel)
theorem envClosed_needed : Attack (without .envClosed) V0 (fun _ ↦ True) ProvesFalse :=
  oneRunFalse (J := out P inpEC) (d := falseThm 1 [] 101) rfl
    (withApproval (goodRun (by trusting_kernels inpEC_unscoped)))
    (by simp only [inpEC]; verifier_checks)
/-- Given as its statement only, `Real.sin` mentions nothing: the same context is
closed. -/
theorem envClosed_stmtOnly (w : Msg) : Check.envClosed.holds P w { inpEC with stmtOnly := [101] } :=
  InOrder.of_noRefs (by decide +kernel)

/-- **Without `namesUnique`**, `Real.pi` is given to the kernels twice. The kernels trust
their context, and accept `False`. -/
def inpNU : Input :=
  { base with
    envOpened := [piDecl, piDecl]
    user := [falseThm 1 [] 100]
    iface := [falseThm 1 [] 100].map meaning }
theorem namesUnique_needed : Attack (without .namesUnique) V0 (fun _ ↦ True) ProvesFalse :=
  oneRunFalse (J := out P inpNU) (d := falseThm 1 [] 100) rfl
    (withApproval (goodRun (by
      trusting_kernels (fun h ↦ absurd h.nodup (by decide +kernel)))))
    (by simp only [inpNU]; verifier_checks)

/-- **Without `notReserved`**, the module declares its own `40 := 0`. The kernels take
the built-in `40` to be `7` and accept `40 = 7`, which a reader reads with the module's
`40`: a published leaf is false. -/
def fake40 : Decl := defn 40 (.num 0)
def thm40 : Decl := thm 1 (.const 40) (.num 7)
def inpNR : Input := { base with user := [fake40, thm40], iface := [fake40, thm40].map meaning }
theorem thm40_untrue : ¬ toySem.Holds
    (readerMeaning P 5 (shown2 (meaning fake40) (meaning thm40))) (meaning thm40) :=
  fun h ↦ falseB_sound (by decide +kernel) (show toyHolds _ (meaning thm40) from h)
theorem notReserved_needed :
    Attack (without .notReserved) V0 (fun _ ↦ True) PublishesUntrue :=
  ⟨approves (out P inpNR), run1 L0 2 7 (out P inpNR), approves_not2 _,
    run1_exec (.inl ⟨rfl, rfl⟩) (withApproval (goodRun (by run_checks))),
    L0, _, 7, 5, _, shown2 (meaning fake40) (meaning thm40), vNode_run1,
    by simp only [inpNR, fake40, thm40, defn, thm]; verifier_checks,
    _, List.mem_cons_of_mem _ (List.mem_singleton_self _),
    thm40_untrue⟩

/-- **Without `openedOnRoot`**, a declaration of no dependency (a theorem of `False`) is
opened. -/
def inpOR : Input :=
  { base with
    opened := [openIn (fakeDep 7) badAxiom []]
    user := [falseThm 1]
    iface := [falseThm 1].map meaning }
theorem openedOnRoot_needed : Attack (without .openedOnRoot) V0 (fun _ ↦ True) ProvesFalse :=
  oneRunFalse (J := out P inpOR) (d := falseThm 1) rfl (withApproval (goodRun (by run_checks)))
    (by simp only [inpOR]; verifier_checks)

/-- **Without `depReceipts`**, a dependency nobody proved (a made-up journal whose
interface states `False`) is used. -/
def inpDR : Input :=
  { base with
    deps := [fakeDep 7]
    opened := [openIn (fakeDep 7) badAxiom []]
    user := [falseThm 1]
    iface := [falseThm 1].map meaning }
theorem depReceipts_needed : Attack (without .depReceipts) V0 (fun _ ↦ True) ProvesFalse :=
  oneRunFalse (J := out P inpDR) (d := falseThm 1) rfl (withApproval (goodRun (by run_checks)))
    (by simp only [inpDR]; verifier_checks)

/-- **Without `finalApproval`**, a final receipt names owner `1`, who never approved it. -/
theorem finalApproval_needed :
    Attack (without .finalApproval) V0 (fun _ ↦ True) OwnerNotApproved :=
  ⟨fun _ _ ↦ False, run1 L0 2 7 JH, by simp, run1_exec (.inl ⟨rfl, rfl⟩)
    (noApproval (goodRun (by run_checks))), L0, _, 7, 5, JH, shown1 thm1,
    vNode_run1, by simp only [JH, inpH]; verifier_checks,
    by simp [OwnerNotApproved, Ap, JH, out, inpH, base]⟩

/-! Two runs: a module run makes dependency `d`; the final run opens a theorem from `d`
and declares theorem `2`. -/

/-- The final run, which opens `thm` from `d` and declares `False` as theorem `2`, proved
with `thm`. -/
def finalOver (d : Journal) (thm : Decl) : Input :=
  { base with
    deps := [d]
    opened := [openIn d thm privPath]
    user := [falseThm 2 [] thm.name]
    exports := [2]
    iface := [falseThm 2 [] thm.name].map meaning }

/-- The usual ending of a two-run attack that publishes `False`. -/
theorem twoRunsFalse {G : Guest Input} {V : Policy} {vrun : VCheck → Prop} {J J' : Journal}
    {i' : Image} {d : Decl} (hd : d.stmt = falseStmt)
    (h4 : Space G Good0 KP0 (Ap (approves J)) (sProve 7 J 4 (.zk i' (.jr J'))))
    (h6 : Space G Good0 KP0 (Ap (approves J)) (sProve i' J' 6 (.data 0)))
    (hacc : ∀ c, vrun c → c.holds P V L0 (.sig 2 (.lists L0)) 7 J (shown1 d)) :
    Attack G V vrun ProvesFalse :=
  ⟨approves J, run2 L0 2 7 J i' J', approves_not2 J, run2_exec (.inl ⟨rfl, rfl⟩) h4 h6,
    L0, _, 7, 5, J, _, vNode_run2, hacc, _, List.mem_singleton_self _, hd⟩

/-- **Without `depsSameEnv`**, a dependency checked over environment `6` (which has a
theorem of `False`) is used over environment `5`. -/
def depEnv6 : Input :=
  { privRun with
    env := 6
    envOpened := [badAxiom]
    user := [falseThm 1]
    iface := [falseThm 1].map meaning }
theorem depsSameEnv_needed : Attack (without .depsSameEnv) V0 (fun _ ↦ True) ProvesFalse :=
  twoRunsFalse (J := out P (finalOver (out P depEnv6) (falseThm 1))) (i' := 7)
    (J' := out P depEnv6) (d := falseThm 2 [] 1) rfl
    (withApproval (goodRun (by run_checks))) (noApproval (goodRun (by run_checks)))
    (by simp only [finalOver, depEnv6, falseThm, thm]; verifier_checks)

/-- **Without `depApprovals`**, owner `1` uses a module of owner `3`, who never approved
it. -/
def thmA : Decl := thm 3 (.num 1) (.num 1)
def depOf3 : Input :=
  { privRun 3 with
    user := [thmA]
    exports := [3]
    iface := [thmA].map meaning }
def thm2 : Decl := thm 2 (.num 1) (.num 1)
def inpDA : Input :=
  { base with
    deps := [out P depOf3]
    opened := [openIn (out P depOf3) thmA privPath]
    user := [thm2]
    exports := [2]
    iface := [thm2].map meaning }
theorem depApprovals_needed :
    Attack (without .depApprovals) V0 (fun _ ↦ True) UsesNotApproved := by
  refine ⟨approves (out P inpDA), run2 L0 2 7 (out P inpDA) 7 (out P depOf3),
    approves_not2 _, run2_exec (.inl ⟨rfl, rfl⟩) (withApproval (goodRun (by run_checks)))
      (noApproval (goodRun (by run_checks))), L0, _, 7, 5, _, shown1 thm2, vNode_run2,
    by simp only [inpDA, depOf3]; verifier_checks, ?_⟩
  intro h
  have hu : ((out P depOf3).iface, (out P depOf3).module, (out P depOf3).owner) ∈
      (out P inpDA).uses := by
    simp [out, inpDA, usesOf, depOf3, privRun, base]
  obtain ⟨d, -, hap⟩ := h _ hu (by simp [KP0])
  simp [Ap, approves, out, depOf3, privRun, base] at hap

/-! Three runs: the attacker's image `9` makes `d2`; image `7` uses it in `d`; the final
run uses `d`. -/

/-- **Without `depsSameImage`**: `d` requires image `9` of its dependencies, so it can use
`d2`, the attacker's; the final run, of image `7`, uses `d`. -/
def depVia9 : Input :=
  { privRun with
    self := 9
    deps := [fakeDep 9]
    opened := [openIn (fakeDep 9) badAxiom []]
    user := [falseThm 1]
    iface := [falseThm 1].map meaning }
theorem depsSameImage_needed :
    Attack (without .depsSameImage) V0 (fun _ ↦ True) ProvesFalse := by
  let J := out P (finalOver (out P depVia9) (falseThm 1))
  exact ⟨approves J, run3 L0 2 7 J 7 (out P depVia9) 9 (fakeDep 9), approves_not2 J,
    run3_exec (.inl ⟨rfl, rfl⟩) (withApproval (goodRun (by run_checks)))
      (noApproval (goodRun (by run_checks))) (attackerProve (badRun (by decide))),
    L0, _, 7, 5, J, shown1 (falseThm 2 [] 1), vNode_run3,
    by simp only [J, finalOver, depVia9, falseThm, thm]; verifier_checks, _,
    List.mem_singleton_self _, rfl⟩

/-! ## Checks of the verifier -/

/-- A public journal of the attacker's image `9`, with one leaf: `False`. -/
def J9 (kernels : List Kernel) : Journal :=
  { self := 9, kernels := kernels, env := 5, owner := 1, uses := [], module := 0,
    isPublic := true, iface := P.C.commit [.pub (meaning (falseThm 1))],
    size := 1 }
/-- Lists that accept image `9`. -/
def L9 : TrustLists :=
  { sequence := 0, notAfter := 1, checkers := [⟨9, [0], 1, [], .accepted⟩], envs := [⟨5, 1, [0], .accepted⟩] }

/-- **Without `signed`**, lists signed by key `3`, not Margin's list key, accept the
attacker's image. -/
theorem signed_needed : Attack full V0 (· ≠ .signed) ProvesFalse :=
  ⟨fun a m ↦ a = 3 ∧ m = .lists L9, run1 L9 3 9 (J9 [0]), by simp,
    run1_exec (.inr ⟨rfl, rfl⟩) (attackerProve (badRun (by decide))),
    L9, _, 9, 5, J9 [0], shown1 (falseThm 1), vNode_run1,
    by simp only [J9, L9]; verifier_checks, _, List.mem_singleton_self _, rfl⟩

/-- **Without `recent`**, a list that Margin's list key signed before it knew that image `9`
is bad (`L9`, sequence `0`) is accepted by a verifier that requires sequence `1`. A6
holds for this verifier: it says nothing about older lists. -/
theorem recent_needed : ∃ (ap : Principal → Msg → Prop) (B : Bundle Strand) (sigs : Msg),
    TrustedLists KP0 ap Good0 GoodEnv0 { V0 with minSeq := 1 } ∧
    Execution full Good0 KP0 ap B ∧ Received B sigs 9 (J9 [0]) ∧
    (∀ c : VCheck, c ≠ .recent →
      c.holds P { V0 with minSeq := 1 } L9 sigs 9 (J9 [0]) (shown1 (falseThm 1))) ∧
    ∃ e ∈ shown1 (falseThm 1), e.stmt = falseStmt := by
  refine ⟨Ap fun a m ↦ a = 2 ∧ m = .lists L9, run1 L9 2 9 (J9 [0]), _, ?_,
    run1_exec (.inr ⟨rfl, rfl⟩) (attackerProve (badRun (by decide))), ⟨_, vNode_run1⟩, ?_,
    _, List.mem_singleton_self _, rfl⟩
  · refine ⟨by simp [ListOK, V0], fun _ ↦ ⟨by simp [KP0], fun L h hs ↦ ?_⟩⟩
    rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;> cases h <;> simp [L0, L9] at hs
  · simp only [J9, L9]; verifier_checks

/-- **Without `configOK`**, a verifier with an empty kernel policy accepts a receipt that
lists no kernel, of an image that also skips `kernelsNonempty` (not needed: with
`configOK`, the policy asks for a kernel): no kernel checked its `False`. -/
def inpNoK : Input :=
  { base with kernels := [], user := [falseThm0 1], iface := [falseThm0 1].map meaning }
theorem configOK_needed :
    Attack (without .kernelsNonempty) { V0 with require := [] } (· ≠ .configOK) ProvesFalse :=
  oneRunFalse (J := out P inpNoK) (d := falseThm0 1) rfl (withApproval (goodRun (by run_checks)))
    (by simp only [inpNoK]; verifier_checks)

/-- **Without `imageListed`**, the attacker's image `11`, listed nowhere, is accepted by a
verifier that also skips `kernelsListed`, which is not needed (it refuses the same
receipts). -/
theorem imageListed_needed :
    Attack full V0 (fun c ↦ c ≠ .imageListed ∧ c ≠ .kernelsListed) ProvesFalse :=
  ⟨fun _ _ ↦ False, run1 L0 2 11 { J9 [0] with self := 11 }, by simp,
    run1_exec (.inl ⟨rfl, rfl⟩) (attackerProve (badRun (by decide))),
    L0, _, 11, 5, { J9 [0] with self := 11 }, shown1 (falseThm 1), vNode_run1,
    by simp only [J9]; verifier_checks,
    _, List.mem_singleton_self _, rfl⟩

/-- **Without `isPublic`**, a module receipt of owner `1`, who never approved it as a
result, is accepted as a final receipt. -/
def inpMod : Input :=
  { privRun with
    user := [thm2]
    exports := [] }
theorem isPublic_needed : Attack full V0 (· ≠ .isPublic) OwnerNotApproved :=
  ⟨fun _ _ ↦ False, run1 L0 2 7 (out P inpMod), by simp, run1_exec (.inl ⟨rfl, rfl⟩)
    (noApproval (goodRun (by run_checks))), L0, _, 7, 5, out P inpMod, [], vNode_run1,
    by simp only [inpMod]; verifier_checks,
    by simp [OwnerNotApproved, Ap, out, inpMod, privRun, base]⟩

/-- **Without `selfId`**, a final run of image `7` that required image `9` of its
dependencies uses the attacker's `d2`. -/
def inpSelf : Input :=
  { base with
    self := 9
    deps := [fakeDep 9]
    opened := [openIn (fakeDep 9) badAxiom []]
    user := [falseThm 1]
    iface := [falseThm 1].map meaning }
theorem selfId_needed : Attack full V0 (· ≠ .selfId) ProvesFalse :=
  ⟨approves (out P inpSelf), run2 L0 2 7 (out P inpSelf) 9 (fakeDep 9), approves_not2 _,
    run2_exec (.inl ⟨rfl, rfl⟩) (withApproval (goodRun (by run_checks)))
      (attackerProve (badRun (by decide))),
    L0, _, 7, 5, _, shown1 (falseThm 1), vNode_run2,
    by simp only [inpSelf]; verifier_checks, _, List.mem_singleton_self _, rfl⟩

/-- **Without `envListed`**, a final run over environment `6` (which has a theorem of
`False`) is accepted. -/
def inpEnv6 : Input :=
  { base with
    env := 6
    envOpened := [badAxiom]
    user := [falseThm 1]
    iface := [falseThm 1].map meaning }
theorem envListed_needed : Attack full V0 (· ≠ .envListed) ProvesFalse :=
  oneRunFalse (J := out P inpEnv6) (d := falseThm 1) rfl (withApproval (goodRun (by run_checks)))
    (by simp only [inpEnv6]; verifier_checks)

/-- **Without `formats`**, a final run over environment `8`, listed for format version `2`
only, is accepted by a verifier of version `1`: to version `1`'s guest, `8` has a theorem of
`False`. -/
def inpEnv8 : Input :=
  { inpEnv6 with env := 8 }
theorem formats_needed : Attack full V0 (· ≠ .formats) ProvesFalse :=
  oneRunFalse (J := out P inpEnv8) (d := falseThm 1) rfl (withApproval (goodRun (by run_checks)))
    (by simp only [inpEnv8, inpEnv6]; verifier_checks)

/-- **Two versions side by side.** Without `formats`, image `9`, listed by Margin's
list key for format version `2` only, is accepted by a verifier of version `1`. To version
`1`, an image of another version is any image: A6 says nothing about it (`ListOK`), so the
model treats it as the attacker's. -/
theorem formatsImage_needed : Attack full V0 (· ≠ .formats) ProvesFalse :=
  ⟨fun _ _ ↦ False, run1 L0 2 9 (J9 [0]), by simp,
    run1_exec (.inl ⟨rfl, rfl⟩) (attackerProve (badRun (by decide))),
    L0, _, 9, 5, J9 [0], shown1 (falseThm 1), vNode_run1,
    by simp only [J9]; verifier_checks,
    _, List.mem_singleton_self _, rfl⟩

/-- **Without `allLeaves`**, the honest receipt `JH` is shown with a leaf it does not have. -/
theorem allLeaves_needed : Attack full V0 (· ≠ .allLeaves) ProvesFalse :=
  oneRunFalse (J := JH) (d := falseThm 1) rfl (withApproval (goodRun fun c _ ↦ checksH c))
    (by simp only [JH, inpH]; verifier_checks)

end MarginModel.Sanity
