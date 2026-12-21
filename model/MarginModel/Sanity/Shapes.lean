/-
# Sanity checks: execution shapes

Three executions, parametric in their messages. In each, list strands make lists `L`,
signer `a` signs them, and a verifier receives the signature and the top receipt
`zk i (jr J)`. Below the top receipt is a chain of zero, one or two receipts, each made
by a prover strand that received the receipt below it (the lowest receives `data 0`).
Whether each prover strand is an honest prover or the attacker's `prove` is a hypothesis.
-/
module

public import MarginModel.Sanity.Setup
public import StrandsLean.Common.SanityTactics

@[expose] public section

namespace MarginModel.Sanity

open MarginModel StrandsLean Node Bundle

/-- One step of building a bundle whose messages contain variables: like `ind_bundle`,
but side conditions are closed by `simp`, `decide` and `rfl` instead of computation. -/
macro "pbundle_step" : tactic => `(tactic| first
  | exact IndBundle.empty
  | refine IndBundle.send0 ?_ (by simp) (by exact trivial) rfl
  | refine IndBundle.send ?_ (by simp) (by simp) (by exact trivial) rfl
  | refine IndBundle.recv0 ?_ (by simp) (by simp) rfl rfl
  | refine IndBundle.recv ?_ (by simp) (by simp) (by simp) rfl rfl)

macro "pbundle" : tactic => `(tactic| (apply IndBundle_sound; repeat pbundle_step))

section
variable (L : TrustLists) (a : Principal) (i : Image) (J : Journal)

abbrev sLists : Strand := (1, [⊕ .lists L])
abbrev sSign : Strand := (2, [⊖ .lists L, ⊕ .sig a (.lists L)])
abbrev sData : Strand := (3, [⊕ .data 0])
abbrev sVer : Strand := (5, [⊖ .sig a (.lists L), ⊖ .zk i (.jr J)])
/-- A prover strand with identifier `id`, receiving `r` and publishing `zk i (jr J)`. -/
abbrev sProve (id : ℕ) (r : Msg) : Strand := (id, [⊖ r, ⊕ .zk i (.jr J)])

/-- The verifier's second node. -/
abbrev vNode : Node Strand := ⟨sVer L a i J, 1⟩

/-- One receipt: `zk i (jr J)`, made from `data 0`. -/
def run1 : Bundle Strand where
  nodes := [⟨sVer L a i J, 1⟩, ⟨sVer L a i J, 0⟩, ⟨sProve i J 4 (.data 0), 1⟩,
    ⟨sProve i J 4 (.data 0), 0⟩, ⟨sData, 0⟩, ⟨sSign L a, 1⟩, ⟨sSign L a, 0⟩, ⟨sLists L, 0⟩]
  intra := [(⟨sVer L a i J, 0⟩, ⟨sVer L a i J, 1⟩),
    (⟨sProve i J 4 (.data 0), 0⟩, ⟨sProve i J 4 (.data 0), 1⟩),
    (⟨sSign L a, 0⟩, ⟨sSign L a, 1⟩)]
  inter := [(⟨sProve i J 4 (.data 0), 1⟩, ⟨sVer L a i J, 1⟩),
    (⟨sSign L a, 1⟩, ⟨sVer L a i J, 0⟩), (⟨sData, 0⟩, ⟨sProve i J 4 (.data 0), 0⟩),
    (⟨sLists L, 0⟩, ⟨sSign L a, 0⟩)]

theorem run1_bundle : IsBundle (run1 L a i J) := by unfold run1; pbundle

variable (i' : Image) (J' : Journal)

/-- Two receipts: `zk i' (jr J')` from `data 0`, then `zk i (jr J)` from it. -/
def run2 : Bundle Strand where
  nodes := [⟨sVer L a i J, 1⟩, ⟨sVer L a i J, 0⟩, ⟨sProve i J 4 (.zk i' (.jr J')), 1⟩,
    ⟨sProve i J 4 (.zk i' (.jr J')), 0⟩, ⟨sProve i' J' 6 (.data 0), 1⟩,
    ⟨sProve i' J' 6 (.data 0), 0⟩, ⟨sData, 0⟩, ⟨sSign L a, 1⟩, ⟨sSign L a, 0⟩,
    ⟨sLists L, 0⟩]
  intra := [(⟨sVer L a i J, 0⟩, ⟨sVer L a i J, 1⟩),
    (⟨sProve i J 4 (.zk i' (.jr J')), 0⟩, ⟨sProve i J 4 (.zk i' (.jr J')), 1⟩),
    (⟨sProve i' J' 6 (.data 0), 0⟩, ⟨sProve i' J' 6 (.data 0), 1⟩),
    (⟨sSign L a, 0⟩, ⟨sSign L a, 1⟩)]
  inter := [(⟨sProve i J 4 (.zk i' (.jr J')), 1⟩, ⟨sVer L a i J, 1⟩),
    (⟨sSign L a, 1⟩, ⟨sVer L a i J, 0⟩),
    (⟨sProve i' J' 6 (.data 0), 1⟩, ⟨sProve i J 4 (.zk i' (.jr J')), 0⟩),
    (⟨sData, 0⟩, ⟨sProve i' J' 6 (.data 0), 0⟩), (⟨sLists L, 0⟩, ⟨sSign L a, 0⟩)]

theorem run2_bundle : IsBundle (run2 L a i J i' J') := by unfold run2; pbundle

variable (i'' : Image) (J'' : Journal)

/-- Three receipts: `zk i'' (jr J'')` from `data 0`, `zk i' (jr J')` from it, then
`zk i (jr J)` from that. -/
def run3 : Bundle Strand where
  nodes := [⟨sVer L a i J, 1⟩, ⟨sVer L a i J, 0⟩, ⟨sProve i J 4 (.zk i' (.jr J')), 1⟩,
    ⟨sProve i J 4 (.zk i' (.jr J')), 0⟩, ⟨sProve i' J' 6 (.zk i'' (.jr J'')), 1⟩,
    ⟨sProve i' J' 6 (.zk i'' (.jr J'')), 0⟩, ⟨sProve i'' J'' 7 (.data 0), 1⟩,
    ⟨sProve i'' J'' 7 (.data 0), 0⟩, ⟨sData, 0⟩, ⟨sSign L a, 1⟩, ⟨sSign L a, 0⟩,
    ⟨sLists L, 0⟩]
  intra := [(⟨sVer L a i J, 0⟩, ⟨sVer L a i J, 1⟩),
    (⟨sProve i J 4 (.zk i' (.jr J')), 0⟩, ⟨sProve i J 4 (.zk i' (.jr J')), 1⟩),
    (⟨sProve i' J' 6 (.zk i'' (.jr J'')), 0⟩, ⟨sProve i' J' 6 (.zk i'' (.jr J'')), 1⟩),
    (⟨sProve i'' J'' 7 (.data 0), 0⟩, ⟨sProve i'' J'' 7 (.data 0), 1⟩),
    (⟨sSign L a, 0⟩, ⟨sSign L a, 1⟩)]
  inter := [(⟨sProve i J 4 (.zk i' (.jr J')), 1⟩, ⟨sVer L a i J, 1⟩),
    (⟨sSign L a, 1⟩, ⟨sVer L a i J, 0⟩),
    (⟨sProve i' J' 6 (.zk i'' (.jr J'')), 1⟩, ⟨sProve i J 4 (.zk i' (.jr J')), 0⟩),
    (⟨sProve i'' J'' 7 (.data 0), 1⟩, ⟨sProve i' J' 6 (.zk i'' (.jr J'')), 0⟩),
    (⟨sData, 0⟩, ⟨sProve i'' J'' 7 (.data 0), 0⟩), (⟨sLists L, 0⟩, ⟨sSign L a, 0⟩)]

theorem run3_bundle : IsBundle (run3 L a i J i' J' i'' J'') := by unfold run3; pbundle

/-- The attacker pairs two messages. -/
abbrev sCat (g h : Msg) : Strand := (10, [⊖ g, ⊖ h, ⊕ .pair g h])
abbrev sData8 : Strand := (8, [⊕ .data 0])

/-- Two receipts side by side: `zk i' (jr J')` and `zk i'' (jr J'')`, each from `data 0`,
paired by the attacker; then `zk i (jr J)` from the pair. -/
def runFork : Bundle Strand where
  nodes := [⟨sVer L a i J, 1⟩, ⟨sVer L a i J, 0⟩,
    ⟨sProve i J 4 (.pair (.zk i' (.jr J')) (.zk i'' (.jr J''))), 1⟩,
    ⟨sProve i J 4 (.pair (.zk i' (.jr J')) (.zk i'' (.jr J''))), 0⟩,
    ⟨sCat (.zk i' (.jr J')) (.zk i'' (.jr J'')), 2⟩,
    ⟨sCat (.zk i' (.jr J')) (.zk i'' (.jr J'')), 1⟩,
    ⟨sProve i'' J'' 7 (.data 0), 1⟩, ⟨sProve i'' J'' 7 (.data 0), 0⟩, ⟨sData8, 0⟩,
    ⟨sCat (.zk i' (.jr J')) (.zk i'' (.jr J'')), 0⟩,
    ⟨sProve i' J' 6 (.data 0), 1⟩, ⟨sProve i' J' 6 (.data 0), 0⟩, ⟨sData, 0⟩,
    ⟨sSign L a, 1⟩, ⟨sSign L a, 0⟩, ⟨sLists L, 0⟩]
  intra := [(⟨sVer L a i J, 0⟩, ⟨sVer L a i J, 1⟩),
    (⟨sProve i J 4 (.pair (.zk i' (.jr J')) (.zk i'' (.jr J''))), 0⟩,
      ⟨sProve i J 4 (.pair (.zk i' (.jr J')) (.zk i'' (.jr J''))), 1⟩),
    (⟨sCat (.zk i' (.jr J')) (.zk i'' (.jr J'')), 1⟩,
      ⟨sCat (.zk i' (.jr J')) (.zk i'' (.jr J'')), 2⟩),
    (⟨sCat (.zk i' (.jr J')) (.zk i'' (.jr J'')), 0⟩,
      ⟨sCat (.zk i' (.jr J')) (.zk i'' (.jr J'')), 1⟩),
    (⟨sProve i'' J'' 7 (.data 0), 0⟩, ⟨sProve i'' J'' 7 (.data 0), 1⟩),
    (⟨sProve i' J' 6 (.data 0), 0⟩, ⟨sProve i' J' 6 (.data 0), 1⟩),
    (⟨sSign L a, 0⟩, ⟨sSign L a, 1⟩)]
  inter := [(⟨sProve i J 4 (.pair (.zk i' (.jr J')) (.zk i'' (.jr J''))), 1⟩, ⟨sVer L a i J, 1⟩),
    (⟨sSign L a, 1⟩, ⟨sVer L a i J, 0⟩),
    (⟨sCat (.zk i' (.jr J')) (.zk i'' (.jr J'')), 2⟩,
      ⟨sProve i J 4 (.pair (.zk i' (.jr J')) (.zk i'' (.jr J''))), 0⟩),
    (⟨sProve i'' J'' 7 (.data 0), 1⟩, ⟨sCat (.zk i' (.jr J')) (.zk i'' (.jr J'')), 1⟩),
    (⟨sData8, 0⟩, ⟨sProve i'' J'' 7 (.data 0), 0⟩),
    (⟨sProve i' J' 6 (.data 0), 1⟩, ⟨sCat (.zk i' (.jr J')) (.zk i'' (.jr J'')), 0⟩),
    (⟨sData, 0⟩, ⟨sProve i' J' 6 (.data 0), 0⟩), (⟨sLists L, 0⟩, ⟨sSign L a, 0⟩)]

theorem runFork_bundle : IsBundle (runFork L a i J i' J' i'' J'') := by unfold runFork; pbundle

end

/-! ## The shapes are executions -/

variable {I : Type} {G : Guest I} {Good : Image → Prop} {KP : Principal → Prop} {Ap : Principal → Msg → Prop} {L : TrustLists} {a : Principal} {i i' i'' : Image}
  {J J' J'' : Journal}

theorem run1_exec (hsign : Ap a (.lists L)) (h4 : Space G Good KP Ap (sProve i J 4 (.data 0))) :
    Execution G Good KP Ap (run1 L a i J) := by
  refine ⟨run1_bundle L a i J, fun n hn ↦ ?_⟩
  simp only [Bundle.mem_def, run1, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact .inr (.verifier _ _ _ _) | exact h4 | exact .inl (.data _ _)
    | exact .inl (.lists _ _) | exact .inr (.approve _ _ _ hsign)

theorem run2_exec (hsign : Ap a (.lists L))
    (h4 : Space G Good KP Ap (sProve i J 4 (.zk i' (.jr J'))))
    (h6 : Space G Good KP Ap (sProve i' J' 6 (.data 0))) :
    Execution G Good KP Ap (run2 L a i J i' J') := by
  refine ⟨run2_bundle L a i J i' J', fun n hn ↦ ?_⟩
  simp only [Bundle.mem_def, run2, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact .inr (.verifier _ _ _ _) | exact h4 | exact h6 | exact .inl (.data _ _)
    | exact .inl (.lists _ _) | exact .inr (.approve _ _ _ hsign)

theorem run3_exec (hsign : Ap a (.lists L))
    (h4 : Space G Good KP Ap (sProve i J 4 (.zk i' (.jr J'))))
    (h6 : Space G Good KP Ap (sProve i' J' 6 (.zk i'' (.jr J''))))
    (h7 : Space G Good KP Ap (sProve i'' J'' 7 (.data 0))) :
    Execution G Good KP Ap (run3 L a i J i' J' i'' J'') := by
  refine ⟨run3_bundle L a i J i' J' i'' J'', fun n hn ↦ ?_⟩
  simp only [Bundle.mem_def, run3, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact .inr (.verifier _ _ _ _) | exact h4 | exact h6 | exact h7
    | exact .inl (.data _ _) | exact .inl (.lists _ _) | exact .inr (.approve _ _ _ hsign)

theorem runFork_exec (hsign : Ap a (.lists L))
    (h4 : Space G Good KP Ap (sProve i J 4 (.pair (.zk i' (.jr J')) (.zk i'' (.jr J'')))))
    (h6 : Space G Good KP Ap (sProve i' J' 6 (.data 0)))
    (h7 : Space G Good KP Ap (sProve i'' J'' 7 (.data 0))) :
    Execution G Good KP Ap (runFork L a i J i' J' i'' J'') := by
  refine ⟨runFork_bundle L a i J i' J' i'' J'', fun n hn ↦ ?_⟩
  simp only [Bundle.mem_def, runFork, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  all_goals first
    | exact .inr (.verifier _ _ _ _) | exact h4 | exact h6 | exact h7
    | exact .inl (.data _ _) | exact .inl (.lists _ _) | exact .inr (.approve _ _ _ hsign)
    | exact .inl (.cat _ _ _)

theorem vNode_runFork : vNode L a i J ∈ runFork L a i J i' J' i'' J'' := by
  simp [runFork, Bundle.mem_def]

theorem vNode_run1 : vNode L a i J ∈ run1 L a i J := by simp [run1, Bundle.mem_def]
theorem vNode_run2 : vNode L a i J ∈ run2 L a i J i' J' := by simp [run2, Bundle.mem_def]
theorem vNode_run3 : vNode L a i J ∈ run3 L a i J i' J' i'' J'' := by
  simp [run3, Bundle.mem_def]

/-! ## Prover strands -/

/-- An honest prover: image `i` on witness `pair r x`, where `x` holds only approved
signatures and no receipts. -/
theorem honestProver {id : ℕ} {r x : Msg} {inp : I} (hrun : G.Run i (.pair r x) inp (.jr J))
    (hsig : ∀ a m, Msg.sig a m ⊏ x → Ap a m) (hzk : ∀ i' d, ¬ Msg.zk i' d ⊏ x) :
    Space G Good KP Ap (sProve i J id r) :=
  .inr (.prover i r x inp (.jr J) id hrun hsig hzk)

/-- The attacker runs image `i` on the message `r` it received. -/
theorem attackerProve {id : ℕ} {r : Msg} {x : I} (hrun : G.Run i r x (.jr J)) :
    Space G Good KP Ap (sProve i J id r) :=
  .inl (.prove i r x (.jr J) id hrun)

end MarginModel.Sanity
