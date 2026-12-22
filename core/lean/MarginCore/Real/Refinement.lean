/-
# The real guest and verifier refine layer 1

**The end of the chain.** `real` is layer 1's `Refinement` for the Rust code with its real
host (`core/src/real.rs`): the declarations, the bytes and the hash inputs are the real
ones. So P1–P8 hold for it: they are `(real A …).soundness`, and so on.

What it assumes of the code outside the crate is `Outside`:

* `hashes`, `no_collision` (A5): SHA-256 is a function `sha`, with no collision in
  `inputs`. A run counts if it hashes only byte strings in `inputs` (`A.outside`): read
  `inputs` as all that the execution hashed;
* `OutsideSays`, in `realGuest` and `RealAccepts` (A1, A2): it takes as verified only the
  receipts and signatures that are there;
* `builtins`: nanoda treats no name specially but those of `builtinNames` (K3).

`kernel_accepts` needs nothing here: `kernels` defines "kernel `k` accepts" as what it says,
and A7 says what that is worth. The trust lists are correct (A6): `lists`.
-/
module

public import MarginCore.Refinement
public import MarginCore.Proofs.Real

@[expose] public noncomputable section

namespace MarginCore

open Aeneas Aeneas.Std Result StrandsLean
open margin_core
open MarginModel hiding Input Opening Source Journal
open MarginModel.Formats (Bytes Digest CollisionIn)

/-- What is assumed of the code outside the crate, and how layer 2 names the kernel IDs
and the module IDs. -/
structure Assumed {S : Type} (O : real.Outside S) where
  sha : Bytes → Digest
  inputs : Set Bytes
  hashes : ∀ {s r}, O.sha256 s = ok r → dg r = sha (toBytes s.val)
  no_collision : ¬ CollisionIn sha inputs
  /-- The standard declarations of the built-in names. -/
  builtins : List (Decl (syn ce.Name ce.Expr ce.Decl))
  builtins_named : ∀ d ∈ builtins, ∀ n ∈ d.names, n ∈ builtinNames
  kernel : KId → Kernel
  module : Mod → Module
  module_inj : Function.Injective module

variable {S : Type} {O : real.Outside S} (A : Assumed O)

/-- The outside of an execution that hashes only `A.inputs`. -/
abbrev Assumed.outside : real.Outside S := keep O A.inputs

/-- How layer 2 reads the values of the code. -/
def Assumed.ideal : Ideal ce.Name ce.Expr ce.Decl D32 KId Mod :=
  (real_correct (keep_hashes A.hashes) A.no_collision A.builtins_named A.kernel A.module_inj).choose

theorem Assumed.ideal_spec : A.ideal.kernel = A.kernel ∧ A.ideal.module = A.module ∧
    A.ideal.Ax = allowedAxioms ∧ A.ideal.builtins = A.builtins ∧ Correct (realHost A.outside) A.ideal ∧
    ∀ {h w}, OutsideSays A.outside A.sha A.inputs A.ideal h w → Says (realHost A.outside) A.ideal ⟨h⟩ w :=
  (real_correct (keep_hashes A.hashes) A.no_collision A.builtins_named A.kernel A.module_inj).choose_spec

theorem Assumed.correct : Correct (realHost A.outside) A.ideal := A.ideal_spec.2.2.2.2.1

theorem Assumed.says {h : S} {w : Msg} (hs : OutsideSays A.outside A.sha A.inputs A.ideal h w) :
    Says (realHost A.outside) A.ideal ⟨h⟩ w := A.ideal_spec.2.2.2.2.2 hs

/-- **The real guest**: a good image commits journal `j` only if `guest::check` passes. -/
def realGuest (Good : Image → Prop) : Guest (RunInput ce.Name ce.Decl D32 KId Mod) where
  Run i w x j := Plain j ∧ (Good i → j = .jr (A.ideal.journal x.journal) ∧
    ∃ h : S, OutsideSays A.outside A.sha A.inputs A.ideal h w ∧
      guest.check (realHost A.outside) ⟨h⟩ x.journal x.input = ok (.Ok ()))
  deps x := x.input.deps.val.map A.ideal.journal
  run_plain h := h.1

theorem realGuest_run {Good : Image → Prop} {i w x j} (h : (realGuest A Good).Run i w x j) :
    (coreGuest (realHost A.outside) A.ideal Good).Run i w x j :=
  ⟨h.1, fun hG ↦ let ⟨hj, o, hs, hc⟩ := h.2 hG; ⟨hj, ⟨o⟩, A.says hs, hc⟩⟩

variable (v : data.Policy D32 KId)

/-- **The real verifier** accepts a receipt if `verifier::verify` passes; `stmts` are the
published leaves, read as a reader reads them. -/
def RealAccepts (a : VInput D32 KId) (stmts : List (kernels (params (realHost A.outside) A.ideal)).Stmt)
    (sigs : Msg) (i : Image) (J : MarginModel.Journal) : Prop :=
  ∃ (h : S) (d : D32) (j : Jr) (leaves : Slice (data.Item ce.Name ce.Decl)),
    OutsideSays A.outside A.sha A.inputs A.ideal h sigs ∧
    verifier.verify (realHost A.outside) ⟨h⟩ v a.now a.lists d j leaves = ok (.Ok ()) ∧
    i = A.ideal.image d ∧ J = A.ideal.journal j ∧
    stmts = shownStmts (params (realHost A.outside) A.ideal) J.env (leaves.val.map itemEntry)

/-- The real verifier admits a receipt if the environment is correct and `verifier::admit`
passes. -/
def RealAdmits (a : VInput D32 KId) (sigs : Msg) (i : Image) (J : MarginModel.Journal) : Prop :=
  (params (realHost A.outside) A.ideal).GoodEnv J.env ∧ ∃ (h : S) (d : D32) (j : Jr),
    OutsideSays A.outside A.sha A.inputs A.ideal h sigs ∧
    verifier.admit (realHost A.outside) ⟨h⟩ v a.now a.lists d j = ok (.Ok ()) ∧
    i = A.ideal.image d ∧ J = A.ideal.journal j

/-- **The real code refines the protocol.** -/
def real {Good : Image → Prop} {KP : Principal → Prop} {Ap : Principal → Msg → Prop}
    (lists : TrustedLists KP Ap Good (params (realHost A.outside) A.ideal).GoodEnv (A.ideal.policy v)) :
    Refinement (realGuest A Good) Good KP Ap (kernels (params (realHost A.outside) A.ideal))
      (VInput D32 KId) :=
  (core A.correct lists).restrict id id (RealAccepts A v)
    (fun _ _ _ _ h ↦ realGuest_run A h)
    (fun _ _ _ _ _ ⟨h, d, j, leaves, hs, hv, hi, hJ, hst⟩ ↦
      ⟨⟨h⟩, d, j, leaves, A.says hs, hv, hi, hJ, hst⟩)
    (fun _ ↦ rfl)
    (RealAdmits A v)
    (fun hG hr ⟨hge, h, d, j, hs, ha, hi, hJ⟩ ↦ by
      subst hi hJ
      obtain ⟨leaves, hv, hc⟩ := admit_verifies A.correct hG (realGuest_run A hr) hge ha
      exact ⟨h, d, j, leaves, hs, hv, rfl, rfl, hc⟩)

/-- **What the real code gives a reader**: if `verifier::verify` accepts a received
receipt, shown `leaves`, the statements shown are true, read as a reader reads them. -/
theorem real_shown_true {Good : Image → Prop} {KP : Principal → Prop} {Ap : Principal → Msg → Prop}
    {B : Bundle Strand} (hE : Execution (realGuest A Good) Good KP Ap B) {h : S} {now : Std.U64}
    {l : data.TrustLists D32 KId} {d : D32} {j : Jr} {leaves : Slice (data.Item ce.Name ce.Decl)}
    {sigs : Msg} (received : Received B sigs (A.ideal.image d) (A.ideal.journal j))
    (hs : OutsideSays A.outside A.sha A.inputs A.ideal h sigs)
    (hacc : verifier.verify (realHost A.outside) ⟨h⟩ v now l d j leaves = ok (.Ok ())) :
    ShownTrue (setting (realHost A.outside) A.ideal Good KP Ap v) (A.ideal.journal j)
      (leaves.val.map itemEntry) :=
  core_shown_true A.correct (hE.mono (g := id) fun _ _ _ _ h ↦ realGuest_run A h) received
    (A.says hs) hacc

end MarginCore
