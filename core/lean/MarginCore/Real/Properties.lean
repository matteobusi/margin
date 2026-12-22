/-
# P1–P8 for the real code

Layer 1's guarantees, for the Rust code as Aeneas translates it. **Nothing is proved about the
code here**: P1–P7 are layer 1's theorems about any refinement, applied to `real`, and the
proofs say so. (P8 is layer 1's theorem about any guest.) Acceptance is spelled out: "the Rust
function `verifier.verify` returned `Ok`".

* `lists` is A6; `hE`, an execution with the attacker, is A1 and A2; `A : Assumed O` is A5 and K3.
* `real_shown_true` is P2 with Margin's own notion of truth (A7, A8): what a reader gets.
-/
module

public import MarginCore.Real.Refinement

@[expose] public noncomputable section

namespace MarginCore

open Aeneas Aeneas.Std Result StrandsLean
open margin_core
open MarginModel hiding Input Opening Source Journal

variable {S : Type} {O : real.Outside S} (A : Assumed O) (v : data.Policy D32 KId)
  {Good : Image → Prop} {KP : Principal → Prop} {Ap : Principal → Msg → Prop} {B : Bundle Strand}

/-- What a reader reads in `leaves`, for a receipt with journal `j`. -/
abbrev Assumed.shown (j : Jr) (leaves : Slice (data.Item ce.Name ce.Decl)) :
    List (kernels (params (realHost A.outside) A.ideal)).Stmt :=
  shownStmts (params (realHost A.outside) A.ideal) (A.ideal.journal j).env (leaves.val.map itemEntry)

/-- A verifier that received signatures `sigs` accepted: `verifier::verify` returned `Ok`. -/
structure Accepted (sigs : Msg) (d : D32) (j : Jr) (leaves : Slice (data.Item ce.Name ce.Decl)) where
  h : S
  now : Std.U64
  lists : data.TrustLists D32 KId
  outside : OutsideSays A.outside A.sha A.inputs A.ideal h sigs
  passed : verifier.verify (realHost A.outside) ⟨h⟩ v now lists d j leaves = ok (.Ok ())

variable {A v} in
theorem Accepted.accepts {sigs : Msg} {d : D32} {j : Jr} {leaves : Slice (data.Item ce.Name ce.Decl)}
    (a : Accepted A v sigs d j leaves) :
    RealAccepts A v ⟨a.now, a.lists⟩ (A.shown j leaves) sigs (A.ideal.image d) (A.ideal.journal j) :=
  ⟨a.h, d, j, leaves, a.outside, a.passed, rfl, rfl, rfl⟩

variable (lists : TrustedLists KP Ap Good (params (realHost A.outside) A.ideal).GoodEnv (A.ideal.policy v))
  (hE : Execution (realGuest A Good) Good KP Ap B)
  {sigs : Msg} {d : D32} {j : Jr} {leaves : Slice (data.Item ce.Name ce.Decl)}

include lists hE in
/-- **P1 Soundness.** -/
theorem real_soundness (received : Received B sigs (A.ideal.image d) (A.ideal.journal j))
    (a : Accepted A v sigs d j leaves) :
    Good (A.ideal.image d) ∧ (A.ideal.journal j).kernels ≠ [] ∧
      A.shown j leaves = (real A v lists).claims (A.ideal.image d) (A.ideal.journal j) ∧
      ∀ s ∈ A.shown j leaves, ∀ k ∈ (A.ideal.journal j).kernels,
        Abstract.Checked _ k ((real A v lists).base (A.ideal.journal j)) s :=
  (real A v lists).soundness hE received a.accepts

include lists hE in
/-- **P2 Truth**, for any notion of truth `Holds`. -/
theorem real_truth (received : Received B sigs (A.ideal.image d) (A.ideal.journal j))
    (a : Accepted A v sigs d j leaves)
    {Holds : (kernels (params (realHost A.outside) A.ideal)).Stmt → Prop}
    (hk : ∃ k ∈ (A.ideal.journal j).kernels, (kernels _).Sound Holds k)
    (hb : ∀ b, (real A v lists).base (A.ideal.journal j) b → Holds b) :
    ∀ s ∈ A.shown j leaves, Holds s :=
  (real A v lists).truth hE received a.accepts hk hb

include hE in
/-- **P2, for a reader**: the statements shown are true, read as a reader reads them, for
every meaning and every set of sound kernels that meet Margin's assumptions (`Assumptions`:
A6, A7, A8). -/
theorem real_shown_true (received : Received B sigs (A.ideal.image d) (A.ideal.journal j))
    (a : Accepted A v sigs d j leaves) :
    ShownTrue (setting (realHost A.outside) A.ideal Good KP Ap v) (A.ideal.journal j)
      (leaves.val.map itemEntry) :=
  refinement_shown_true (setting (realHost A.outside) A.ideal Good KP Ap v) (real A v)
    (fun _ ↦ rfl) (fun _ ↦ rfl) hE received (fun _ ↦ a.accepts)
    fun c _ ↦ verify_holds A.correct (A.says a.outside) a.passed c

include lists hE in
/-- **P3 Approval.** -/
theorem real_approval (received : Received B sigs (A.ideal.image d) (A.ideal.journal j))
    (a : Accepted A v sigs d j leaves) :
    Abstract.Approved KP Ap (real A v lists).owner (real A v lists).uses (A.ideal.journal j) :=
  (real A v lists).approval hE received a.accepts

include lists in
/-- **P4 Attribution.** -/
theorem real_attribution {i : Image} (hG : Good i) {J J' : MarginModel.Journal}
    (h : Abstract.InTree (realGuest A Good) i J J') :
    Abstract.owners (real A v lists).owner (real A v lists).uses J' ⊆
      Abstract.owners (real A v lists).owner (real A v lists).uses J :=
  (real A v lists).attribution hG h

include lists in
/-- **P5 Completeness**: what a good image commits, and the verifier admits, it accepts,
shown all that the receipt claims. -/
theorem real_completeness {a : VInput D32 KId} {i : Image} {w : Msg}
    {x : RunInput ce.Name ce.Decl D32 KId Mod} {J : MarginModel.Journal} (hG : Good i)
    (hr : (realGuest A Good).Run i w x (.jr J)) (hadm : RealAdmits A v a sigs i J) :
    RealAccepts A v a ((real A v lists).claims i J) sigs i J :=
  (real A v lists).completeness hG hr hadm

include lists in
/-- **P6 Zero knowledge**: private inputs with the same view give the same prover. -/
theorem real_zero_knowledge {i : Image} (hG : Good i) {r y y' : Msg}
    {x x' : RunInput ce.Name ce.Decl D32 KId Mod} {m m' : Msg} (n : ℕ)
    (hr : (realGuest A Good).Run i (.pair r y) x m) (hr' : (realGuest A Good).Run i (.pair r y') x' m')
    (hs : (real A v lists).SameView x x') :
    ((n, [⊖ r, ⊕ .zk i m]) : Strand) = (n, [⊖ r, ⊕ .zk i m']) :=
  (real A v lists).zero_knowledge hG n hr hr' hs

include hE in
/-- **P7 Hiding.** `a3` is A3. -/
theorem real_hiding {LooksSame : MarginModel.Journal → MarginModel.Journal → Prop}
    (a3 : (real A v lists).KeysHide B LooksSame) {i : Image} (hG : Good i) {w w' : Msg}
    {x x' : RunInput ce.Name ce.Decl D32 KId Mod} {J J' : MarginModel.Journal} {m : ℕ} {ks : List ℕ}
    (hr : (realGuest A Good).Run i w x (.jr J)) (hr' : (realGuest A Good).Run i w' x' (.jr J'))
    (hs : (real A v lists).Sealed m ks x x')
    (hclosed : ∀ k ∈ ks, ∀ n, (⟨(n, [⊕ .sealKey m k]), 0⟩ : Node Strand) ∉ B)
    (hkept : ∀ n, (⟨(n, [⊕ .seed m]), 0⟩ : Node Strand) ∉ B) : LooksSame J J' :=
  (real A v lists).hiding hE a3 hG hr hr' hs hclosed hkept

include hE in
/-- **P8 Composition**: a tree of runs of the real guest made every receipt that is seen of a
good image. (Layer 1 proves it for the executions of any guest.) -/
theorem real_composition (i : Image) (m : Msg) (hs : Abstract.Seen B (.zk i m)) :
    Abstract.Valid (realGuest A Good) Good KP Ap i m :=
  Abstract.Properties.receipts_valid hE i m hs

end MarginCore
