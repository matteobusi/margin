/-
Margin's protocol as a strand space, on top of StrandsLean.

Spike: the zero-knowledge receipt as a symbolic primitive `zk i j` ("image `i` produced
journal `j`"), whose subterms are the image and the journal but never the witness.
-/
import StrandsLean.Common.MinimalMPT
import StrandsLean.Common.EmbeddedTraceStrands
import StrandsLean.Common.StrandsTactics

set_option linter.unusedTactic false

namespace MarginModel

open StrandsLean Node Bundle

/-! ### Messages -/

/-- Messages. Principals, images and data are natural numbers. -/
inductive Msg where
  /-- The void term (never in a trace). -/
  | τ : Msg
  /-- Public data: hashes, names, image IDs, roots. The penetrator can say any of them. -/
  | data : ℕ → Msg
  /-- A secret atom: a proof the prover keeps (never said by the penetrator). -/
  | sec : ℕ → Msg
  /-- The signing key of principal `a`. -/
  | priv : ℕ → Msg
  /-- The signature of principal `a` on `m` (ML-DSA-87). It does not hide `m`. -/
  | sig : ℕ → Msg → Msg
  /-- Pairing. -/
  | pair : Msg → Msg → Msg
  /-- A receipt: image `i` ran on some witness and committed journal `j`. -/
  | zk : ℕ → Msg → Msg
  deriving DecidableEq, Repr

/-- Subterms. The witness of a receipt is not a subterm: this is zero knowledge. -/
def Subterm (a : Msg) : Msg → Prop
  | .τ => a = .τ
  | .data d => a = .data d
  | .sec x => a = .sec x
  | .priv k => a = .priv k
  | .sig k m => a = .sig k m ∨ Subterm a m
  | .pair g h => a = .pair g h ∨ Subterm a g ∨ Subterm a h
  | .zk i j => a = .zk i j ∨ Subterm a j

instance instDecidableSubterm (a : Msg) : (b : Msg) → Decidable (Subterm a b)
  | .τ | .data _ | .sec _ | .priv _ => inferInstanceAs (Decidable (a = _))
  | .sig _ m =>
    have := instDecidableSubterm a m
    inferInstanceAs (Decidable (_ ∨ _))
  | .pair g h =>
    have := instDecidableSubterm a g
    have := instDecidableSubterm a h
    inferInstanceAs (Decidable (_ ∨ _ ∨ _))
  | .zk _ j =>
    have := instDecidableSubterm a j
    inferInstanceAs (Decidable (_ ∨ _))

instance : TermSig Msg where
  subterm := Subterm
  τ := .τ

abbrev Strand : Type := EmbeddedTraceStrand Msg

section SubtermLemmas
variable {a g h m j : Msg} {d x k i : ℕ}
@[simp, term_simps] theorem sub_τ : a ⊏ Msg.τ ↔ a = .τ := Iff.rfl
@[simp, term_simps] theorem sub_data : a ⊏ Msg.data d ↔ a = .data d := Iff.rfl
@[simp, term_simps] theorem sub_sec : a ⊏ Msg.sec x ↔ a = .sec x := Iff.rfl
@[simp, term_simps] theorem sub_priv : a ⊏ Msg.priv k ↔ a = .priv k := Iff.rfl
@[simp, term_simps] theorem sub_sig : a ⊏ Msg.sig k m ↔ a = .sig k m ∨ a ⊏ m := Iff.rfl
@[simp, term_simps] theorem sub_pair : a ⊏ Msg.pair g h ↔ a = .pair g h ∨ a ⊏ g ∨ a ⊏ h :=
  Iff.rfl
@[simp, term_simps] theorem sub_zk : a ⊏ Msg.zk i j ↔ a = .zk i j ∨ a ⊏ j := Iff.rfl
@[simp, term_simps] theorem τ_eq : (TermSig.τ : Msg) = Msg.τ := rfl
end SubtermLemmas

theorem sub_refl (a : Msg) : a ⊏ a := by cases a <;> simp

theorem sub_trans {a b c : Msg} (hab : a ⊏ b) (hbc : b ⊏ c) : a ⊏ c := by
  induction c with
  | τ | data | sec | priv => simp_all
  | sig k m ih => simp only [sub_sig] at hbc ⊢; rcases hbc with rfl | h <;> simp_all
  | pair g h ihg ihh => simp only [sub_pair] at hbc ⊢; rcases hbc with rfl | h | h <;> simp_all
  | zk i j ih => simp only [sub_zk] at hbc ⊢; rcases hbc with rfl | h <;> simp_all

/-- Plain data: what a journal is made of (bytes, hashes). -/
def Plain : Msg → Prop
  | .data _ => True
  | .pair g h => Plain g ∧ Plain h
  | _ => False

/-- Only data and pairs occur in plain data. -/
theorem Plain.sub {j a : Msg} (hj : Plain j) (ha : a ⊏ j) : Plain a := by
  induction j with
  | data => simp_all
  | pair g h ihg ihh =>
    simp only [Plain, sub_pair] at hj ha
    rcases ha with rfl | ha | ha
    · exact ⟨hj.1, hj.2⟩
    · exact ihg hj.1 ha
    · exact ihh hj.2 ha
  | _ => simp [Plain] at hj

@[simp] theorem Plain.not_zk {j : Msg} {i : ℕ} {r : Msg} (hj : Plain j) : ¬ Msg.zk i r ⊏ j :=
  fun h ↦ by simpa [Plain] using hj.sub h
@[simp] theorem Plain.not_sig {j : Msg} {k : ℕ} {m : Msg} (hj : Plain j) : ¬ Msg.sig k m ⊏ j :=
  fun h ↦ by simpa [Plain] using hj.sub h
@[simp] theorem Plain.not_priv {j : Msg} {k : ℕ} (hj : Plain j) : ¬ Msg.priv k ⊏ j :=
  fun h ↦ by simpa [Plain] using hj.sub h
@[simp] theorem Plain.not_sec {j : Msg} {x : ℕ} (hj : Plain j) : ¬ Msg.sec x ⊏ j :=
  fun h ↦ by simpa [Plain] using hj.sub h

/-! ### The guest

The guest is abstract: a relation `Run i w j` ("image `i` on witness `w` commits `j`") and
three facts about it, which are what `margin-core` must guarantee. -/

structure Guest where
  /-- Image `i`, run on witness `w`, commits journal `j`. -/
  Run : ℕ → Msg → Msg → Prop
  /-- The dependency journals that journal `j` names. -/
  deps : Msg → List Msg
  /-- The approvals `(a, m)` (signer, signed journal) a run committing `j` checks. -/
  approvals : Msg → List (ℕ × Msg)
  /-- A journal is plain data. -/
  run_plain : ∀ {i w j}, Run i w j → Plain j
  /-- The guest checks each dependency receipt, with the same image (`env::verify`). -/
  run_deps : ∀ {i w j}, Run i w j → ∀ d ∈ deps j, Msg.zk i d ⊏ w
  /-- The guest checks each approval it needs. -/
  run_approvals : ∀ {i w j}, Run i w j → ∀ p ∈ approvals j, Msg.sig p.1 p.2 ⊏ w

variable (G : Guest)

/-! ### Roles -/

/-- Penetrator strands. `KP a`: the key of `a` is compromised. The penetrator can prove
any statement it has a witness for (`prove`). -/
inductive Pen (KP : ℕ → Prop) : Strand → Prop
  | data (d i : ℕ) : Pen KP (i, [⊕ .data d])
  | flush (g : Msg) (i : ℕ) : Pen KP (i, [⊖ g])
  | tee (g : Msg) (i : ℕ) : Pen KP (i, [⊖ g, ⊕ g, ⊕ g])
  | cat (g h : Msg) (i : ℕ) : Pen KP (i, [⊖ g, ⊖ h, ⊕ .pair g h])
  | sep (g h : Msg) (i : ℕ) : Pen KP (i, [⊖ .pair g h, ⊕ g, ⊕ h])
  | key (a i : ℕ) : KP a → Pen KP (i, [⊕ .priv a])
  | sign (a : ℕ) (m : Msg) (i : ℕ) : Pen KP (i, [⊖ .priv a, ⊖ m, ⊕ .sig a m])
  | unsign (a : ℕ) (m : Msg) (i : ℕ) : Pen KP (i, [⊖ .sig a m, ⊕ m])
  | journal (img : ℕ) (j : Msg) (i : ℕ) : Pen KP (i, [⊖ .zk img j, ⊕ j])
  | prove (img : ℕ) (w j : Msg) (i : ℕ) : G.Run img w j → Pen KP (i, [⊖ w, ⊕ .zk img j])

/-- Honest strands. `Ap a m`: principal `a` decides to approve `m`.

The honest prover's witness is `pair r x`: `r` (the dependency receipts it was sent) comes
from the network; `x` (proofs, approvals it was given) stays private. It holds only genuine
approvals and no receipts in `x`. -/
inductive Honest (Ap : ℕ → Msg → Prop) : Strand → Prop
  | approve (a : ℕ) (m : Msg) (i : ℕ) : Ap a m → Honest Ap (i, [⊖ m, ⊕ .sig a m])
  | prover (img : ℕ) (r x j : Msg) (i : ℕ) :
      G.Run img (.pair r x) j →
      (∀ a m, Msg.sig a m ⊏ x → Ap a m) →
      (∀ i' d, ¬ Msg.zk i' d ⊏ x) →
      Honest Ap (i, [⊖ r, ⊕ .zk img j])
  | verifier (img : ℕ) (j : Msg) (i : ℕ) : Honest Ap (i, [⊖ .zk img j])

/-- The strand space. -/
def Space (KP : ℕ → Prop) (Ap : ℕ → Msg → Prop) (s : Strand) : Prop :=
  Pen G KP s ∨ Honest G Ap s

/-! ### The minimal-node argument, packaged -/

open Classical in
/-- If some node of a bundle satisfies `p`, some node of the bundle is the first positive
node of its strand that satisfies `p`. -/
theorem exists_mpt {B : Bundle Strand} (hB : IsBundle B) (p : Msg → Prop) {n : Node Strand}
    (hn : n ∈ B) (hp : p (unsTerm n)) :
    ∃ m ∈ B, Mpt m (tr m.strand).length (tr m.strand) p := by
  have hne : nodesWith p B ≠ [] := List.ne_nil_of_mem (N_iff_inC_p.mpr ⟨hn, hp⟩)
  obtain ⟨m, hin, hmin⟩ := exists_minimal_bundle hB hne
  exact ⟨m, (N_iff_inC_p.mp hin).1, minimal_N_then_mpt hB rfl hin hmin⟩

/-! ### P1 and P4: soundness and composition -/

/-- A journal is valid for image `i`: some witness makes `i` commit it, and its
dependencies are valid too. -/
inductive Valid (i : ℕ) : Msg → Prop
  | mk (w j : Msg) : G.Run i w j → (∀ d ∈ G.deps j, Valid i d) → Valid i j

variable {G} {KP : ℕ → Prop} {Ap : ℕ → Msg → Prop} {B : Bundle Strand}

/-- **P1 + P4.** Every receipt that occurs in a bundle is valid, dependencies included. -/
theorem receipt_valid (hB : IsBundle B) (hS : BundleInSS B (Space G KP Ap)) (i : ℕ) :
    ∀ n ∈ B, ∀ j, Msg.zk i j ⊏ unsTerm n → Valid G i j := by
  intro n hn j hj
  by_contra hv
  let p : Msg → Prop := fun t ↦ ∃ j, Msg.zk i j ⊏ t ∧ ¬ Valid G i j
  obtain ⟨⟨s, k⟩, hm, hmpt⟩ := exists_mpt hB p hn ⟨j, hj, hv⟩
  -- a failing run has a failing dependency, whose receipt is in the witness
  have hdep : ∀ w j, G.Run i w j → ¬ Valid G i j → p w := fun w j hr hnv ↦ by
    by_contra hpw
    exact hnv (.mk w j hr fun d hd ↦ by_contra fun hdv ↦ hpw ⟨d, G.run_deps hr d hd, hdv⟩)
  rcases hS _ hm with hpen | hhon
  · cases hpen with
    | prove img w j' _ hr =>
      simp [Mpt, Mpti, p, SignedTerm.IsPositive] at hmpt
      obtain ⟨hall, ⟨x, hx, hnv⟩, -⟩ := hmpt
      rcases hx with ⟨rfl, rfl⟩ | hx
      · obtain ⟨d, hd, hdv⟩ := hdep _ _ hr hnv
        exact hdv (hall d hd)
      · exact (G.run_plain hr).not_zk hx
    | _ => simp [Mpt, Mpti, p, SignedTerm.IsPositive] at hmpt <;> aesop
  · cases hhon with
    | prover img r x j' _ hr _ hx =>
      simp [Mpt, Mpti, p, SignedTerm.IsPositive] at hmpt
      obtain ⟨hall, ⟨y, hy, hnv⟩, -⟩ := hmpt
      rcases hy with ⟨rfl, rfl⟩ | hy
      · obtain ⟨d, hd, hdv⟩ := hdep _ _ hr hnv
        simp only [sub_pair, reduceCtorEq, false_or] at hd
        rcases hd with hd | hd
        · exact hdv (hall d hd)
        · exact hx _ _ hd
      · exact (G.run_plain hr).not_zk hy
    | _ => simp [Mpt, Mpti, p, SignedTerm.IsPositive] at hmpt <;> aesop

/-- **P1.** A receipt in a bundle has a witness. -/
theorem soundness (hB : IsBundle B) (hS : BundleInSS B (Space G KP Ap)) {i : ℕ} {j : Msg}
    {n : Node Strand} (hn : n ∈ B) (hj : Msg.zk i j ⊏ unsTerm n) : ∃ w, G.Run i w j := by
  cases receipt_valid hB hS i n hn j hj with
  | mk w _ hr _ => exact ⟨w, hr⟩

/-! ### P2: approvals -/

/-- The first node of a two-node strand is in the bundle with its second. -/
theorem first_mem (hB : IsBundle B) {i : ℕ} {t u : SignedTerm Msg} {k : ℕ}
    (hm : (⟨(i, [t, u]), k⟩ : Node Strand) ∈ B) (hk : k = 1) :
    (⟨(i, [t, u]), 0⟩ : Node Strand) ∈ B :=
  mem_of_mem_of_index_lt hB hm (by omega)

theorem unsTerm_first {i : ℕ} {w : Msg} {u : SignedTerm Msg} :
    unsTerm (⟨(i, [⊖ w, u]), 0⟩ : Node Strand) = w := rfl

/-- An uncompromised signing key never occurs in a bundle. -/
theorem key_secret (hB : IsBundle B) (hS : BundleInSS B (Space G KP Ap)) {a : ℕ}
    (ha : ¬ KP a) : ∀ n ∈ B, ¬ Msg.priv a ⊏ unsTerm n := by
  intro n hn hk
  obtain ⟨⟨s, k⟩, hm, hmpt⟩ := exists_mpt hB (Msg.priv a ⊏ ·) hn hk
  rcases hS _ hm with hpen | hhon
  · cases hpen with
    | prove _ _ _ _ hr =>
      simp [Mpt, Mpti, SignedTerm.IsPositive] at hmpt
      exact (G.run_plain hr).not_priv hmpt.2.1
    | _ => simp [Mpt, Mpti, SignedTerm.IsPositive] at hmpt <;> aesop
  · cases hhon with
    | prover _ _ _ _ _ hr =>
      simp [Mpt, Mpti, SignedTerm.IsPositive] at hmpt
      exact (G.run_plain hr).not_priv hmpt.2.1
    | _ => simp [Mpt, Mpti, SignedTerm.IsPositive] at hmpt <;> aesop

/-- A signature of an uncompromised principal that occurs in a bundle was approved. -/
theorem sig_approved (hB : IsBundle B) (hS : BundleInSS B (Space G KP Ap)) {a : ℕ} {m : Msg}
    (ha : ¬ KP a) {n : Node Strand} (hn : n ∈ B) (hs : Msg.sig a m ⊏ unsTerm n) : Ap a m := by
  obtain ⟨⟨s, k⟩, hm, hmpt⟩ := exists_mpt hB (Msg.sig a m ⊏ ·) hn hs
  rcases hS _ hm with hpen | hhon
  · cases hpen with
    | prove _ _ _ _ hr =>
      simp [Mpt, Mpti, SignedTerm.IsPositive] at hmpt
      exact absurd hmpt.2.1 (G.run_plain hr).not_sig
    | sign a' m' i' =>
      simp [Mpt, Mpti, SignedTerm.IsPositive] at hmpt
      obtain ⟨hnot, ⟨rfl, -⟩ | h, rfl⟩ := hmpt
      swap
      · exact absurd h hnot
      exact absurd (sub_refl (Msg.priv _)) <|
        key_secret hB hS ha _ (mem_of_mem_of_index_lt (i := 0) hB hm (by omega))
    | _ => simp [Mpt, Mpti, SignedTerm.IsPositive] at hmpt <;> aesop
  · cases hhon with
    | prover _ _ _ _ _ hr =>
      simp [Mpt, Mpti, SignedTerm.IsPositive] at hmpt
      exact absurd hmpt.2.1 (G.run_plain hr).not_sig
    | approve a' m' _ hap =>
      simp [Mpt, Mpti, SignedTerm.IsPositive] at hmpt
      obtain ⟨hnot, ⟨rfl, rfl⟩ | h, -⟩ := hmpt
      · exact hap
      · exact absurd h hnot
    | _ => simp [Mpt, Mpti, SignedTerm.IsPositive] at hmpt

/-- **P2.** If a receipt occurs in a bundle, every approval its run checked, by an
uncompromised principal, was given by that principal. -/
theorem approval (hB : IsBundle B) (hS : BundleInSS B (Space G KP Ap)) {i : ℕ} {j : Msg}
    {n : Node Strand} (hn : n ∈ B) (hj : Msg.zk i j ⊏ unsTerm n)
    {a : ℕ} {m : Msg} (hp : (a, m) ∈ G.approvals j) (ha : ¬ KP a) : Ap a m := by
  obtain ⟨⟨s, k⟩, hm, hmpt⟩ := exists_mpt hB (Msg.zk i j ⊏ ·) hn hj
  rcases hS _ hm with hpen | hhon
  · cases hpen with
    | prove img w j' i' hr =>
      simp [Mpt, Mpti, SignedTerm.IsPositive] at hmpt
      obtain ⟨-, ⟨rfl, rfl⟩ | h, rfl⟩ := hmpt
      · exact sig_approved hB hS ha (first_mem hB hm rfl) (G.run_approvals hr _ hp)
      · exact absurd h (G.run_plain hr).not_zk
    | _ => simp [Mpt, Mpti, SignedTerm.IsPositive] at hmpt <;> aesop
  · cases hhon with
    | prover img r x j' i' hr hgen _ =>
      simp [Mpt, Mpti, SignedTerm.IsPositive] at hmpt
      obtain ⟨-, ⟨rfl, rfl⟩ | h, rfl⟩ := hmpt
      · have hs := G.run_approvals hr _ hp
        simp only [sub_pair, reduceCtorEq, false_or] at hs
        rcases hs with hs | hs
        · exact sig_approved hB hS ha (first_mem hB hm rfl) hs
        · exact hgen _ _ hs
      · exact absurd h (G.run_plain hr).not_zk
    | _ => simp [Mpt, Mpti, SignedTerm.IsPositive] at hmpt <;> aesop

/-! ### P3: what the prover keeps stays private -/

/-- **P3.** A secret atom (a proof the honest prover keeps in its private witness `x`)
never occurs in a bundle, although the prover publishes receipts over it. -/
theorem proofs_private (hB : IsBundle B) (hS : BundleInSS B (Space G KP Ap)) (y : ℕ) :
    ∀ n ∈ B, ¬ Msg.sec y ⊏ unsTerm n := by
  intro n hn hy
  obtain ⟨⟨s, k⟩, hm, hmpt⟩ := exists_mpt hB (Msg.sec y ⊏ ·) hn hy
  rcases hS _ hm with hpen | hhon
  · cases hpen with
    | prove _ _ _ _ hr =>
      simp [Mpt, Mpti, SignedTerm.IsPositive] at hmpt
      exact (G.run_plain hr).not_sec hmpt.2.1
    | _ => simp [Mpt, Mpti, SignedTerm.IsPositive] at hmpt <;> aesop
  · cases hhon with
    | prover _ _ _ _ _ hr =>
      simp [Mpt, Mpti, SignedTerm.IsPositive] at hmpt
      exact (G.run_plain hr).not_sec hmpt.2.1
    | _ => simp [Mpt, Mpti, SignedTerm.IsPositive] at hmpt <;> aesop

end MarginModel
