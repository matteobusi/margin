/- Proofs: the strand-space arguments (minimal elements). -/
module

public import StrandsLean.Common.MinimalMPT
public import StrandsLean.Common.StrandsTactics
public import MarginModel.Protocol

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace MarginModel

open StrandsLean Node Bundle

section SubtermLemmas
variable {a g h m j : Msg} {d x k i : ℕ} {J : Journal} {L : TrustLists}
@[simp, term_simps] theorem sub_τ : a ⊏ Msg.τ ↔ a = .τ := Iff.rfl
@[simp, term_simps] theorem sub_data : a ⊏ Msg.data d ↔ a = .data d := Iff.rfl
@[simp, term_simps] theorem sub_jr : a ⊏ Msg.jr J ↔ a = .jr J := Iff.rfl
@[simp, term_simps] theorem sub_lists : a ⊏ Msg.lists L ↔ a = .lists L := Iff.rfl
@[simp, term_simps] theorem sub_sec : a ⊏ Msg.sec x ↔ a = .sec x := Iff.rfl
@[simp, term_simps] theorem sub_salt : a ⊏ Msg.salt x ↔ a = .salt x := Iff.rfl
@[simp, term_simps] theorem sub_leafSalt : a ⊏ Msg.leafSalt x k ↔ a = .leafSalt x k := Iff.rfl
@[simp, term_simps] theorem sub_priv : a ⊏ Msg.priv k ↔ a = .priv k := Iff.rfl
@[simp, term_simps] theorem sub_sig : a ⊏ Msg.sig k m ↔ a = .sig k m ∨ a ⊏ m := Iff.rfl
@[simp, term_simps] theorem sub_pair : a ⊏ Msg.pair g h ↔ a = .pair g h ∨ a ⊏ g ∨ a ⊏ h :=
  Iff.rfl
@[simp, term_simps] theorem sub_zk : a ⊏ Msg.zk i j ↔ a = .zk i j ∨ a ⊏ j := Iff.rfl
@[simp, term_simps] theorem τ_eq : (TermSig.τ : Msg) = Msg.τ := rfl
end SubtermLemmas

theorem sub_refl (a : Msg) : a ⊏ a := by cases a <;> simp

/-- Only plain data occurs in plain data. -/
theorem Plain.sub {j a : Msg} (hj : Plain j) (ha : a ⊏ j) : Plain a := by
  induction j with
  | data | jr | lists => simp_all [Plain]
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
@[simp] theorem Plain.not_salt {j : Msg} {x : ℕ} (hj : Plain j) : ¬ Msg.salt x ⊏ j :=
  fun h ↦ by simpa [Plain] using hj.sub h
@[simp] theorem Plain.not_leafSalt {j : Msg} {x k : ℕ} (hj : Plain j) :
    ¬ Msg.leafSalt x k ⊏ j :=
  fun h ↦ by simpa [Plain] using hj.sub h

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

variable {G : Guest} {KP : ℕ → Prop} {Ap : ℕ → Msg → Prop} {B : Bundle Strand}

/-- The first node of a strand is in the bundle with any later node. -/
theorem first_mem (hB : IsBundle B) {s : Strand} {k : ℕ} (hm : (⟨s, k⟩ : Node Strand) ∈ B)
    (hk : 0 < k) : (⟨s, 0⟩ : Node Strand) ∈ B :=
  mem_of_mem_of_index_lt hB hm hk

/-! ### Keys and signatures -/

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

/-! ### Receipts are valid (the basis of P4) -/

/-- **P1 + P2 + P4.** Every receipt that occurs in a bundle is valid. -/
theorem receipt_valid (hB : IsBundle B) (hS : BundleInSS B (Space G KP Ap)) (i : ℕ) :
    ∀ n ∈ B, ∀ j, Msg.zk i j ⊏ unsTerm n → Valid G KP Ap i j := by
  intro n hn j hj
  by_contra hv
  let p : Msg → Prop := fun t ↦ ∃ j, Msg.zk i j ⊏ t ∧ ¬ Valid G KP Ap i j
  obtain ⟨⟨s, k⟩, hm, hmpt⟩ := exists_mpt hB p hn ⟨j, hj, hv⟩
  -- a run whose signatures are approved and that is not valid has an invalid receipt in
  -- its witness
  have hdep : ∀ w j, G.Run i w j → (∀ a m, Msg.sig a m ⊏ w → ¬ KP a → Ap a m) →
      ¬ Valid G KP Ap i j → p w := fun w j hr hsig hnv ↦ by
    by_contra hpw
    exact hnv (.mk w j hr hsig fun d hd ↦ by_contra fun hdv ↦ hpw ⟨d, hd, hdv⟩)
  rcases hS _ hm with hpen | hhon
  · cases hpen with
    | prove img w j' _ hr =>
      simp [Mpt, Mpti, p, SignedTerm.IsPositive] at hmpt
      obtain ⟨hall, ⟨x, hx, hnv⟩, rfl⟩ := hmpt
      rcases hx with ⟨rfl, rfl⟩ | hx
      · have h0 := first_mem hB hm Nat.one_pos
        obtain ⟨d, hd, hdv⟩ := hdep _ _ hr
          (fun a m hs ha ↦ sig_approved hB hS ha h0 hs) hnv
        exact hdv (hall d hd)
      · exact (G.run_plain hr).not_zk hx
    | _ => simp [Mpt, Mpti, p, SignedTerm.IsPositive] at hmpt <;> aesop
  · cases hhon with
    | prover img r x j' _ hr hgen hx =>
      simp [Mpt, Mpti, p, SignedTerm.IsPositive] at hmpt
      obtain ⟨hall, ⟨y, hy, hnv⟩, rfl⟩ := hmpt
      rcases hy with ⟨rfl, rfl⟩ | hy
      · have h0 := first_mem hB hm Nat.one_pos
        have hsig : ∀ a m, Msg.sig a m ⊏ Msg.pair r x → ¬ KP a → Ap a m := by
          intro a m hs ha
          simp only [sub_pair, reduceCtorEq, false_or] at hs
          rcases hs with hs | hs
          · exact sig_approved hB hS ha h0 hs
          · exact hgen _ _ hs
        obtain ⟨d, hd, hdv⟩ := hdep _ _ hr hsig hnv
        simp only [sub_pair, reduceCtorEq, false_or] at hd
        rcases hd with hd | hd
        · exact hdv (hall d hd)
        · exact hx _ _ hd
      · exact (G.run_plain hr).not_zk hy
    | _ => simp [Mpt, Mpti, p, SignedTerm.IsPositive] at hmpt <;> aesop

/-! ### What the prover keeps is never sent -/

/-- A secret atom (a proof the honest prover keeps in its private witness `x`)
never occurs in a bundle, although the prover publishes receipts over it. -/
theorem proofs_not_sent (hB : IsBundle B) (hS : BundleInSS B (Space G KP Ap)) (y : ℕ) :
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

/-! ### Salts -/

/-- No run's salt is ever sent: its owner keeps it, and a receipt does not show its
witness (A1). -/
theorem salt_not_sent (hB : IsBundle B) (hS : BundleInSS B (Space G KP Ap)) (m : ℕ) :
    ∀ n ∈ B, ¬ Msg.salt m ⊏ unsTerm n := by
  intro n hn hy
  obtain ⟨⟨s, k⟩, hm, hmpt⟩ := exists_mpt hB (Msg.salt m ⊏ ·) hn hy
  rcases hS _ hm with hpen | hhon
  · cases hpen with
    | prove _ _ _ _ hr =>
      simp [Mpt, Mpti, SignedTerm.IsPositive] at hmpt
      exact (G.run_plain hr).not_salt hmpt.2.1
    | _ => simp [Mpt, Mpti, SignedTerm.IsPositive] at hmpt <;> aesop
  · cases hhon with
    | prover _ _ _ _ _ hr =>
      simp [Mpt, Mpti, SignedTerm.IsPositive] at hmpt
      exact (G.run_plain hr).not_salt hmpt.2.1
    | _ => simp [Mpt, Mpti, SignedTerm.IsPositive] at hmpt <;> aesop

/-- A leaf's salt that occurs in a bundle was sent by an opening of that leaf. -/
theorem leafSalt_opened (hB : IsBundle B) (hS : BundleInSS B (Space G KP Ap)) {m k : ℕ}
    {n : Node Strand} (hn : n ∈ B) (hy : Msg.leafSalt m k ⊏ unsTerm n) :
    ∃ i, (⟨(i, [⊕ .leafSalt m k]), 0⟩ : Node Strand) ∈ B := by
  obtain ⟨⟨s, j⟩, hm, hmpt⟩ := exists_mpt hB (Msg.leafSalt m k ⊏ ·) hn hy
  rcases hS _ hm with hpen | hhon
  · cases hpen with
    | prove _ _ _ _ hr =>
      simp [Mpt, Mpti, SignedTerm.IsPositive] at hmpt
      exact absurd hmpt.2.1 (G.run_plain hr).not_leafSalt
    | leafSalt m' k' i' =>
      simp [Mpt, Mpti, SignedTerm.IsPositive] at hmpt
      obtain ⟨-, -, rfl⟩ := hmpt
      exact absurd (sub_refl (Msg.salt m')) <|
        salt_not_sent hB hS m' _ (mem_of_mem_of_index_lt (i := 0) hB hm (by omega))
    | _ => simp [Mpt, Mpti, SignedTerm.IsPositive] at hmpt <;> aesop
  · cases hhon with
    | prover _ _ _ _ _ hr =>
      simp [Mpt, Mpti, SignedTerm.IsPositive] at hmpt
      exact absurd hmpt.2.1 (G.run_plain hr).not_leafSalt
    | opening m' k' i' =>
      simp [Mpt, Mpti, SignedTerm.IsPositive] at hmpt
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hmpt
      exact ⟨i', hm⟩
    | _ => simp [Mpt, Mpti, SignedTerm.IsPositive] at hmpt <;> aesop

end MarginModel
