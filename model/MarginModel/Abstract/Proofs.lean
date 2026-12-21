/- Layer 1, proofs: the strand-space arguments (each by the first node where a message
appears), for any journals, trust lists and guest; and that a guest with fewer runs has
fewer executions and valid journals. -/
module

public import StrandsLean.Common.MinimalMPT
public import StrandsLean.Common.StrandsTactics
public import MarginModel.Abstract.Protocol

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace MarginModel.Abstract

open StrandsLean Node Bundle

variable {J L : Type} [DecidableEq J] [DecidableEq L]

section SubtermLemmas
variable {a g h m j : Msg J L} {d x k : ℕ} {i : Image} {pk : Principal} {jj : J} {l : L}
@[simp, term_simps] theorem sub_τ : a ⊏ (Msg.τ : Msg J L) ↔ a = .τ := Iff.rfl
@[simp, term_simps] theorem sub_data : a ⊏ Msg.data (J := J) (L := L) d ↔ a = .data d := Iff.rfl
@[simp, term_simps] theorem sub_jr : a ⊏ Msg.jr (L := L) jj ↔ a = .jr jj := Iff.rfl
@[simp, term_simps] theorem sub_lists : a ⊏ Msg.lists (J := J) l ↔ a = .lists l := Iff.rfl
@[simp, term_simps] theorem sub_seed : a ⊏ Msg.seed (J := J) (L := L) x ↔ a = .seed x := Iff.rfl
@[simp, term_simps] theorem sub_sealKey : a ⊏ Msg.sealKey (J := J) (L := L) x k ↔ a = .sealKey x k := Iff.rfl
@[simp, term_simps] theorem sub_priv : a ⊏ Msg.priv (J := J) (L := L) pk ↔ a = .priv pk := Iff.rfl
@[simp, term_simps] theorem sub_sig : a ⊏ Msg.sig pk m ↔ a = .sig pk m ∨ a ⊏ m := Iff.rfl
@[simp, term_simps] theorem sub_pair : a ⊏ Msg.pair g h ↔ a = .pair g h ∨ a ⊏ g ∨ a ⊏ h :=
  Iff.rfl
@[simp, term_simps] theorem sub_zk : a ⊏ Msg.zk i j ↔ a = .zk i j ∨ a ⊏ j := Iff.rfl
@[simp, term_simps] theorem τ_eq : (TermSig.τ : Msg J L) = Msg.τ := rfl
end SubtermLemmas

theorem sub_refl (a : Msg J L) : a ⊏ a := by cases a <;> simp

/-- Only plain data occurs in plain data. -/
theorem Plain.sub {j a : Msg J L} (hj : Plain j) (ha : a ⊏ j) : Plain a := by
  induction j with
  | data | jr | lists => simp_all [Plain]
  | pair g h ihg ihh =>
    simp only [Plain, sub_pair] at hj ha
    rcases ha with rfl | ha | ha
    · exact ⟨hj.1, hj.2⟩
    · exact ihg hj.1 ha
    · exact ihh hj.2 ha
  | _ => simp [Plain] at hj

@[simp] theorem Plain.not_zk {j : Msg J L} {i : Image} {r : Msg J L} (hj : Plain j) : ¬ Msg.zk i r ⊏ j :=
  fun h ↦ by simpa [Plain] using hj.sub h
@[simp] theorem Plain.not_sig {j : Msg J L} {k : Principal} {m : Msg J L} (hj : Plain j) : ¬ Msg.sig k m ⊏ j :=
  fun h ↦ by simpa [Plain] using hj.sub h
@[simp] theorem Plain.not_priv {j : Msg J L} {k : Principal} (hj : Plain j) : ¬ Msg.priv k ⊏ j :=
  fun h ↦ by simpa [Plain] using hj.sub h
@[simp] theorem Plain.not_seed {j : Msg J L} {x : ℕ} (hj : Plain j) : ¬ Msg.seed x ⊏ j :=
  fun h ↦ by simpa [Plain] using hj.sub h
@[simp] theorem Plain.not_sealKey {j : Msg J L} {x k : ℕ} (hj : Plain j) :
    ¬ Msg.sealKey x k ⊏ j :=
  fun h ↦ by simpa [Plain] using hj.sub h

/-! ### The minimal-node argument, packaged -/

open Classical in
/-- If some node of a bundle satisfies `p`, some node of the bundle is the first positive
node of its strand that satisfies `p`. -/
theorem exists_mpt {B : Bundle (Strand J L)} (hB : IsBundle B) (p : Msg J L → Prop) {n : Node (Strand J L)}
    (hn : n ∈ B) (hp : p (unsTerm n)) :
    ∃ m ∈ B, Mpt m (tr m.strand).length (tr m.strand) p := by
  have hne : nodesWith p B ≠ [] := List.ne_nil_of_mem (N_iff_inC_p.mpr ⟨hn, hp⟩)
  obtain ⟨m, hin, hmin⟩ := exists_minimal_bundle hB hne
  exact ⟨m, (N_iff_inC_p.mp hin).1, minimal_N_then_mpt hB rfl hin hmin⟩

variable {I : Type} {G : Guest J L I} {Good : Image → Prop} {KP : Principal → Prop} {Ap : Principal → Msg J L → Prop} {B : Bundle (Strand J L)}

/-- The first node of a strand is in the bundle with any later node. -/
theorem first_mem (hB : IsBundle B) {s : Strand J L} {k : ℕ} (hm : (⟨s, k⟩ : Node (Strand J L)) ∈ B)
    (hk : 0 < k) : (⟨s, 0⟩ : Node (Strand J L)) ∈ B :=
  mem_of_mem_of_index_lt hB hm hk

/-! ### Keys and signatures -/

/-- An uncompromised signing key never occurs in a bundle. -/
theorem key_secret (hB : IsBundle B) (hS : BundleInSS B (Space G Good KP Ap)) {a : Principal}
    (ha : ¬ KP a) : ∀ n ∈ B, ¬ Msg.priv a ⊏ unsTerm n := by
  intro n hn hk
  obtain ⟨⟨s, k⟩, hm, hmpt⟩ := exists_mpt hB (Msg.priv a ⊏ ·) hn hk
  rcases hS _ hm with hpen | hhon
  · cases hpen with
    | prove _ _ _ _ _ hr =>
      simp [Mpt, Mpti, SignedTerm.IsPositive] at hmpt
      exact (G.run_plain hr).not_priv hmpt.2.1
    | forge _ _ _ _ _ hj =>
      simp [Mpt, Mpti, SignedTerm.IsPositive] at hmpt
      exact hj.not_priv hmpt.2.1
    | _ => simp [Mpt, Mpti, SignedTerm.IsPositive] at hmpt <;> aesop
  · cases hhon with
    | prover _ _ _ _ _ _ hr =>
      simp [Mpt, Mpti, SignedTerm.IsPositive] at hmpt
      exact (G.run_plain hr).not_priv hmpt.2.1
    | _ => simp [Mpt, Mpti, SignedTerm.IsPositive] at hmpt <;> aesop

/-- A signature of an uncompromised principal that occurs in a bundle was approved. -/
theorem sig_approved (hB : IsBundle B) (hS : BundleInSS B (Space G Good KP Ap)) {a : Principal} {m : Msg J L}
    (ha : ¬ KP a) {n : Node (Strand J L)} (hn : n ∈ B) (hs : Msg.sig a m ⊏ unsTerm n) : Ap a m := by
  obtain ⟨⟨s, k⟩, hm, hmpt⟩ := exists_mpt hB (Msg.sig a m ⊏ ·) hn hs
  rcases hS _ hm with hpen | hhon
  · cases hpen with
    | prove _ _ _ _ _ hr =>
      simp [Mpt, Mpti, SignedTerm.IsPositive] at hmpt
      exact absurd hmpt.2.1 (G.run_plain hr).not_sig
    | forge _ _ _ _ _ hj =>
      simp [Mpt, Mpti, SignedTerm.IsPositive] at hmpt
      exact absurd hmpt.2.1 hj.not_sig
    | sign a' m' i' =>
      simp [Mpt, Mpti, SignedTerm.IsPositive] at hmpt
      obtain ⟨hnot, ⟨rfl, -⟩ | h, rfl⟩ := hmpt
      swap
      · exact absurd h hnot
      exact absurd (sub_refl (Msg.priv _)) <|
        key_secret hB hS ha _ (mem_of_mem_of_index_lt (i := 0) hB hm (by omega))
    | _ => simp [Mpt, Mpti, SignedTerm.IsPositive] at hmpt <;> aesop
  · cases hhon with
    | prover _ _ _ _ _ _ hr =>
      simp [Mpt, Mpti, SignedTerm.IsPositive] at hmpt
      exact absurd hmpt.2.1 (G.run_plain hr).not_sig
    | approve a' m' _ hap =>
      simp [Mpt, Mpti, SignedTerm.IsPositive] at hmpt
      obtain ⟨hnot, ⟨rfl, rfl⟩ | h, -⟩ := hmpt
      · exact hap
      · exact absurd h hnot
    | _ => simp [Mpt, Mpti, SignedTerm.IsPositive] at hmpt

/-! ### Receipts are valid (P8) -/

/-- **P8, the basis of P1, P3 and P4.** Every receipt that occurs in a bundle is valid. -/
theorem receipt_valid (hB : IsBundle B) (hS : BundleInSS B (Space G Good KP Ap)) (i : Image) :
    ∀ n ∈ B, ∀ j, Msg.zk i j ⊏ unsTerm n → Valid G Good KP Ap i j := by
  intro n hn j hj
  by_contra hv
  let p : Msg J L → Prop := fun t ↦ ∃ i j, Msg.zk i j ⊏ t ∧ ¬ Valid G Good KP Ap i j
  obtain ⟨⟨s, k⟩, hm, hmpt⟩ := exists_mpt hB p hn ⟨i, j, hj, hv⟩
  -- a run whose signatures are approved and that is not valid has an invalid receipt in
  -- its witness
  have hdep : ∀ i w x j, G.Run i w x j → (∀ a m, Msg.sig a m ⊏ w → ¬ KP a → Ap a m) →
      ¬ Valid G Good KP Ap i j → p w := fun i w x j hr hsig hnv ↦ by
    by_contra hpw
    exact hnv (.mk i w x j hr hsig fun i' d hd ↦ by_contra fun hdv ↦ hpw ⟨i', d, hd, hdv⟩)
  rcases hS _ hm with hpen | hhon
  · cases hpen with
    | prove img w x' j' _ hr =>
      simp [Mpt, Mpti, p, SignedTerm.IsPositive] at hmpt
      obtain ⟨hall, ⟨i, x, hx, hnv⟩, rfl⟩ := hmpt
      rcases hx with ⟨rfl, rfl⟩ | hx
      · have h0 := first_mem hB hm Nat.one_pos
        obtain ⟨i', d, hd, hdv⟩ := hdep _ _ _ _ hr
          (fun a m hs ha ↦ sig_approved hB hS ha h0 hs) hnv
        exact hdv (hall i' d hd)
      · exact (G.run_plain hr).not_zk hx
    | forge img w j' _ hg hj =>
      simp [Mpt, Mpti, p, SignedTerm.IsPositive] at hmpt
      obtain ⟨-, ⟨i, x, hx, hnv⟩, rfl⟩ := hmpt
      rcases hx with ⟨rfl, rfl⟩ | hx
      · exact hnv (.forged _ _ hg hj)
      · exact hj.not_zk hx
    | _ => simp [Mpt, Mpti, p, SignedTerm.IsPositive] at hmpt <;> aesop
  · cases hhon with
    | prover img r x inp j' _ hr hgen hx =>
      simp [Mpt, Mpti, p, SignedTerm.IsPositive] at hmpt
      obtain ⟨hall, ⟨i, y, hy, hnv⟩, rfl⟩ := hmpt
      rcases hy with ⟨rfl, rfl⟩ | hy
      · have h0 := first_mem hB hm Nat.one_pos
        have hsig : ∀ a m, Msg.sig a m ⊏ Msg.pair r x → ¬ KP a → Ap a m := by
          intro a m hs ha
          simp only [sub_pair, reduceCtorEq, false_or] at hs
          rcases hs with hs | hs
          · exact sig_approved hB hS ha h0 hs
          · exact hgen _ _ hs
        obtain ⟨i', d, hd, hdv⟩ := hdep _ _ _ _ hr hsig hnv
        simp only [sub_pair, reduceCtorEq, false_or] at hd
        rcases hd with hd | hd
        · exact hdv (hall i' d hd)
        · exact hx _ _ hd
      · exact (G.run_plain hr).not_zk hy
    | _ => simp [Mpt, Mpti, p, SignedTerm.IsPositive] at hmpt <;> aesop

/-! ### Seeds and keys of sealed parts -/

/-- A run's seed that occurs in a bundle was stolen: its owner keeps it, and a receipt does
not show its witness (A1). -/
theorem seed_stolen (hB : IsBundle B) (hS : BundleInSS B (Space G Good KP Ap)) {m : ℕ}
    {n : Node (Strand J L)} (hn : n ∈ B) (hy : Msg.seed m ⊏ unsTerm n) :
    ∃ i, (⟨(i, [⊕ .seed m]), 0⟩ : Node (Strand J L)) ∈ B := by
  obtain ⟨⟨s, k⟩, hm, hmpt⟩ := exists_mpt hB (Msg.seed m ⊏ ·) hn hy
  rcases hS _ hm with hpen | hhon
  · cases hpen with
    | prove _ _ _ _ _ hr =>
      simp [Mpt, Mpti, SignedTerm.IsPositive] at hmpt
      exact absurd hmpt.2.1 (G.run_plain hr).not_seed
    | forge _ _ _ _ _ hj =>
      simp [Mpt, Mpti, SignedTerm.IsPositive] at hmpt
      exact absurd hmpt.2.1 hj.not_seed
    | steal m' i' =>
      simp [Mpt, Mpti, SignedTerm.IsPositive] at hmpt
      obtain ⟨rfl, rfl⟩ := hmpt
      exact ⟨i', hm⟩
    | _ => simp [Mpt, Mpti, SignedTerm.IsPositive] at hmpt <;> aesop
  · cases hhon with
    | prover _ _ _ _ _ _ hr =>
      simp [Mpt, Mpti, SignedTerm.IsPositive] at hmpt
      exact absurd hmpt.2.1 (G.run_plain hr).not_seed
    | _ => simp [Mpt, Mpti, SignedTerm.IsPositive] at hmpt <;> aesop

/-- A part's key that occurs in a bundle was sent by an opening of that part, or the seed
of its run was stolen. -/
theorem sealKey_opened (hB : IsBundle B) (hS : BundleInSS B (Space G Good KP Ap)) {m k : ℕ}
    {n : Node (Strand J L)} (hn : n ∈ B) (hy : Msg.sealKey m k ⊏ unsTerm n) :
    (∃ i, (⟨(i, [⊕ .sealKey m k]), 0⟩ : Node (Strand J L)) ∈ B) ∨
      ∃ i, (⟨(i, [⊕ .seed m]), 0⟩ : Node (Strand J L)) ∈ B := by
  obtain ⟨⟨s, j⟩, hm, hmpt⟩ := exists_mpt hB (Msg.sealKey m k ⊏ ·) hn hy
  rcases hS _ hm with hpen | hhon
  · cases hpen with
    | prove _ _ _ _ _ hr =>
      simp [Mpt, Mpti, SignedTerm.IsPositive] at hmpt
      exact absurd hmpt.2.1 (G.run_plain hr).not_sealKey
    | forge _ _ _ _ _ hj =>
      simp [Mpt, Mpti, SignedTerm.IsPositive] at hmpt
      exact absurd hmpt.2.1 hj.not_sealKey
    | derive m' k' i' =>
      simp [Mpt, Mpti, SignedTerm.IsPositive] at hmpt
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hmpt
      exact .inr <| seed_stolen hB hS (mem_of_mem_of_index_lt (i := 0) hB hm (by omega))
        (sub_refl _)
    | _ => simp [Mpt, Mpti, SignedTerm.IsPositive] at hmpt <;> aesop
  · cases hhon with
    | prover _ _ _ _ _ _ hr =>
      simp [Mpt, Mpti, SignedTerm.IsPositive] at hmpt
      exact absurd hmpt.2.1 (G.run_plain hr).not_sealKey
    | opening m' k' i' =>
      simp [Mpt, Mpti, SignedTerm.IsPositive] at hmpt
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hmpt
      exact .inl ⟨i', hm⟩
    | _ => simp [Mpt, Mpti, SignedTerm.IsPositive] at hmpt <;> aesop

/-! ### What a verifier receives -/

/-- The signatures a verifier receives are authentic: they occur in the bundle. -/
theorem received_authentic (hE : Execution G Good KP Ap B) {sigs : Msg J L} {i : Image} {j : J}
    (h : Received B sigs i j) : Authentic KP Ap sigs :=
  let ⟨_, hn⟩ := h
  fun _ _ hs hk ↦ sig_approved hE.1 hE.2 hk (first_mem hE.1 hn Nat.one_pos) hs

/-! ### A guest with fewer runs -/

variable {I' : Type} {G' : Guest J L I'} {g : I' → I}

/-- A guest that runs only as `G` does (its inputs read by `g`) has no more strands than
`G`. -/
theorem Space.mono (runs : ∀ i w x j, G'.Run i w x j → G.Run i w (g x) j)
    {s : Strand J L} (h : Space G' Good KP Ap s) : Space G Good KP Ap s := by
  rcases h with h | h
  · refine .inl ?_
    cases h with
    | prove img w x j i hr => exact .prove img w (g x) j i (runs _ _ _ _ hr)
    | forge img w j i hg hj => exact .forge img w j i hg hj
    | _ => constructor <;> assumption
  · refine .inr ?_
    cases h with
    | prover img r x inp j i hr h1 h2 => exact .prover img r x (g inp) j i (runs _ _ _ _ hr) h1 h2
    | _ => constructor <;> assumption

/-- An execution with a guest that runs only as `G` does is an execution with `G`. -/
theorem Execution.mono (runs : ∀ i w x j, G'.Run i w x j → G.Run i w (g x) j)
    (hE : Execution G' Good KP Ap B) : Execution G Good KP Ap B :=
  ⟨hE.1, fun n hn ↦ Space.mono runs (hE.2 n hn)⟩

/-- A journal valid with a guest that runs only as `G` does is valid with `G`. -/
theorem Valid.mono (runs : ∀ i w x j, G'.Run i w x j → G.Run i w (g x) j)
    {i : Image} {j : Msg J L} (h : Valid G' Good KP Ap i j) : Valid G Good KP Ap i j := by
  induction h with
  | mk i w x j hr ha _ ih => exact .mk i w (g x) j (runs _ _ _ _ hr) ha ih
  | forged i j hg hj => exact .forged i j hg hj

/-- A statement checked by a sound kernel, from a true base, is true. -/
theorem Checked.holds {K : Kernels} {k : K.Id} {Base Holds : K.Stmt → Prop} {s : K.Stmt}
    (h : Checked K k Base s) (hk : K.Sound Holds k) (hb : ∀ b, Base b → Holds b) : Holds s := by
  induction h with
  | base s hs => exact hb s hs
  | step ctx s p hacc _ ih => exact hk ctx s p hacc ih

end MarginModel.Abstract

namespace MarginModel

export Abstract (sub_τ sub_data sub_jr sub_lists sub_seed sub_sealKey sub_priv sub_sig
  sub_pair sub_zk τ_eq sub_refl exists_mpt first_mem key_secret sig_approved receipt_valid
  seed_stolen sealKey_opened received_authentic)

end MarginModel
