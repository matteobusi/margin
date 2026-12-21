/- Layer 1, proofs: the strand-space arguments (each by the first node where a message
appears), for any journals, trust lists and guest; and `Refinement.restrict`, which
builds a refinement from another. -/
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
@[simp, term_simps] theorem sub_sec : a ⊏ Msg.sec (J := J) (L := L) x ↔ a = .sec x := Iff.rfl
@[simp, term_simps] theorem sub_salt : a ⊏ Msg.salt (J := J) (L := L) x ↔ a = .salt x := Iff.rfl
@[simp, term_simps] theorem sub_leafSalt : a ⊏ Msg.leafSalt (J := J) (L := L) x k ↔ a = .leafSalt x k := Iff.rfl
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
@[simp] theorem Plain.not_sec {j : Msg J L} {x : ℕ} (hj : Plain j) : ¬ Msg.sec x ⊏ j :=
  fun h ↦ by simpa [Plain] using hj.sub h
@[simp] theorem Plain.not_salt {j : Msg J L} {x : ℕ} (hj : Plain j) : ¬ Msg.salt x ⊏ j :=
  fun h ↦ by simpa [Plain] using hj.sub h
@[simp] theorem Plain.not_leafSalt {j : Msg J L} {x k : ℕ} (hj : Plain j) :
    ¬ Msg.leafSalt x k ⊏ j :=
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

variable {G : Guest J L} {Good : Image → Prop} {KP : Principal → Prop} {Ap : Principal → Msg J L → Prop} {B : Bundle (Strand J L)}

/-! ### Executions are StrandsLean's bundles -/

theorem msgAt_eq (n : Node (Strand J L)) : msgAt n = term n := rfl

theorem interstrand_iff {m n : Node (Strand J L)} :
    m ⟶ n ↔ ∃ t, msgAt m = ⊕ t ∧ msgAt n = ⊖ t := by
  simp only [Interstrand, msgAt_eq]
  split <;> simp_all [eq_comm]

theorem isNegative_iff {n : Node (Strand J L)} : IsNegative n ↔ ∃ t, msgAt n = ⊖ t := by
  simp only [IsNegative, msgAt_eq]
  split <;> simp_all

theorem edgeRel_edges (B : Bundle (Strand J L)) :
    EdgeRel B.edges = fun a b ↦ (a, b) ∈ B.intra ∨ (a, b) ∈ B.inter := by
  funext a b
  simp [EdgeRel, edges, List.mem_union_iff]

/-- **`Execution` is StrandsLean's strand-space bundle**, written out. -/
theorem execution_iff : Execution G Good KP Ap B ↔ IsBundle B ∧ BundleInSS B (Space G Good KP Ap) := by
  constructor
  · intro h
    refine ⟨⟨⟨fun m n hmn ↦ (h.intra m n hmn).2.2.symm, fun m n hmn ↦ interstrand_iff.2 (h.inter m n hmn).2.2,
      fun n ⟨n', hn⟩ ↦ ?_, fun n ⟨n', hn⟩ ↦ ?_⟩, fun n hn hneg ↦ h.received n hn (isNegative_iff.1 hneg),
      fun m n hm hnm ↦ h.from_start n m hm hnm.symm, fun n hc ↦ h.acyclic n ?_⟩, h.roles⟩
    · rcases hn with hn | hn
      · exact (h.intra _ _ hn).1
      · exact (h.intra _ _ hn).2.1
    · rcases hn with hn | hn
      · exact (h.inter _ _ hn).1
      · exact (h.inter _ _ hn).2.1
    · simpa [BundleLt, edgeRel_edges] using hc
  · rintro ⟨hB, hS⟩
    refine ⟨hS, fun m n hmn ↦ ⟨hB.intra_nodes m ⟨n, .inl hmn⟩, hB.intra_nodes n ⟨m, .inr hmn⟩,
      (hB.intra_sub m n hmn).symm⟩, fun m n hn hmn ↦ hB.intra_closed n m hn hmn.symm,
      fun m n hmn ↦ ⟨hB.inter_nodes m ⟨n, .inl hmn⟩, hB.inter_nodes n ⟨m, .inr hmn⟩,
      interstrand_iff.1 (hB.inter_sub m n hmn)⟩,
      fun n hn hneg ↦ hB.inter_unique n hn (isNegative_iff.2 hneg), fun n hc ↦ hB.acyclic n ?_⟩
    simpa [BundleLt, edgeRel_edges] using hc

theorem Execution.bundle (h : Execution G Good KP Ap B) : IsBundle B := (execution_iff.1 h).1
theorem Execution.inSS (h : Execution G Good KP Ap B) : BundleInSS B (Space G Good KP Ap) :=
  (execution_iff.1 h).2
theorem Execution.ofBundle (hB : IsBundle B) (hS : BundleInSS B (Space G Good KP Ap)) :
    Execution G Good KP Ap B := execution_iff.2 ⟨hB, hS⟩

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
    | prove _ _ _ _ hr =>
      simp [Mpt, Mpti, SignedTerm.IsPositive] at hmpt
      exact (G.run_plain hr).not_priv hmpt.2.1
    | forge _ _ _ _ _ hj =>
      simp [Mpt, Mpti, SignedTerm.IsPositive] at hmpt
      exact hj.not_priv hmpt.2.1
    | _ => simp [Mpt, Mpti, SignedTerm.IsPositive] at hmpt <;> aesop
  · cases hhon with
    | prover _ _ _ _ _ hr =>
      simp [Mpt, Mpti, SignedTerm.IsPositive] at hmpt
      exact (G.run_plain hr).not_priv hmpt.2.1
    | _ => simp [Mpt, Mpti, SignedTerm.IsPositive] at hmpt <;> aesop

/-- A signature of an uncompromised principal that occurs in a bundle was approved. -/
theorem sig_approved (hB : IsBundle B) (hS : BundleInSS B (Space G Good KP Ap)) {a : Principal} {m : Msg J L}
    (ha : ¬ KP a) {n : Node (Strand J L)} (hn : n ∈ B) (hs : Msg.sig a m ⊏ unsTerm n) : Ap a m := by
  obtain ⟨⟨s, k⟩, hm, hmpt⟩ := exists_mpt hB (Msg.sig a m ⊏ ·) hn hs
  rcases hS _ hm with hpen | hhon
  · cases hpen with
    | prove _ _ _ _ hr =>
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
theorem receipt_valid (hB : IsBundle B) (hS : BundleInSS B (Space G Good KP Ap)) (i : Image) :
    ∀ n ∈ B, ∀ j, Msg.zk i j ⊏ unsTerm n → Valid G Good KP Ap i j := by
  intro n hn j hj
  by_contra hv
  let p : Msg J L → Prop := fun t ↦ ∃ j, Msg.zk i j ⊏ t ∧ ¬ Valid G Good KP Ap i j
  obtain ⟨⟨s, k⟩, hm, hmpt⟩ := exists_mpt hB p hn ⟨j, hj, hv⟩
  -- a run whose signatures are approved and that is not valid has an invalid receipt in
  -- its witness
  have hdep : ∀ w j, G.Run i w j → (∀ a m, Msg.sig a m ⊏ w → ¬ KP a → Ap a m) →
      ¬ Valid G Good KP Ap i j → p w := fun w j hr hsig hnv ↦ by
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
    | forge img w j' _ hg hj =>
      simp [Mpt, Mpti, p, SignedTerm.IsPositive] at hmpt
      obtain ⟨-, ⟨x, hx, hnv⟩, rfl⟩ := hmpt
      rcases hx with ⟨rfl, rfl⟩ | hx
      · exact hnv (.forged _ hg hj)
      · exact hj.not_zk hx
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
theorem proofs_not_sent (hB : IsBundle B) (hS : BundleInSS B (Space G Good KP Ap)) (y : ℕ) :
    ∀ n ∈ B, ¬ Msg.sec y ⊏ unsTerm n := by
  intro n hn hy
  obtain ⟨⟨s, k⟩, hm, hmpt⟩ := exists_mpt hB (Msg.sec y ⊏ ·) hn hy
  rcases hS _ hm with hpen | hhon
  · cases hpen with
    | prove _ _ _ _ hr =>
      simp [Mpt, Mpti, SignedTerm.IsPositive] at hmpt
      exact (G.run_plain hr).not_sec hmpt.2.1
    | forge _ _ _ _ _ hj =>
      simp [Mpt, Mpti, SignedTerm.IsPositive] at hmpt
      exact hj.not_sec hmpt.2.1
    | _ => simp [Mpt, Mpti, SignedTerm.IsPositive] at hmpt <;> aesop
  · cases hhon with
    | prover _ _ _ _ _ hr =>
      simp [Mpt, Mpti, SignedTerm.IsPositive] at hmpt
      exact (G.run_plain hr).not_sec hmpt.2.1
    | _ => simp [Mpt, Mpti, SignedTerm.IsPositive] at hmpt <;> aesop

/-! ### Salts -/

/-- No run's salt is ever sent: its owner keeps it, and a receipt does not show its
witness (A1). -/
theorem salt_not_sent (hB : IsBundle B) (hS : BundleInSS B (Space G Good KP Ap)) (m : ℕ) :
    ∀ n ∈ B, ¬ Msg.salt m ⊏ unsTerm n := by
  intro n hn hy
  obtain ⟨⟨s, k⟩, hm, hmpt⟩ := exists_mpt hB (Msg.salt m ⊏ ·) hn hy
  rcases hS _ hm with hpen | hhon
  · cases hpen with
    | prove _ _ _ _ hr =>
      simp [Mpt, Mpti, SignedTerm.IsPositive] at hmpt
      exact (G.run_plain hr).not_salt hmpt.2.1
    | forge _ _ _ _ _ hj =>
      simp [Mpt, Mpti, SignedTerm.IsPositive] at hmpt
      exact hj.not_salt hmpt.2.1
    | _ => simp [Mpt, Mpti, SignedTerm.IsPositive] at hmpt <;> aesop
  · cases hhon with
    | prover _ _ _ _ _ hr =>
      simp [Mpt, Mpti, SignedTerm.IsPositive] at hmpt
      exact (G.run_plain hr).not_salt hmpt.2.1
    | _ => simp [Mpt, Mpti, SignedTerm.IsPositive] at hmpt <;> aesop

/-- A leaf's salt that occurs in a bundle was sent by an opening of that leaf. -/
theorem leafSalt_opened (hB : IsBundle B) (hS : BundleInSS B (Space G Good KP Ap)) {m k : ℕ}
    {n : Node (Strand J L)} (hn : n ∈ B) (hy : Msg.leafSalt m k ⊏ unsTerm n) :
    ∃ i, (⟨(i, [⊕ .leafSalt m k]), 0⟩ : Node (Strand J L)) ∈ B := by
  obtain ⟨⟨s, j⟩, hm, hmpt⟩ := exists_mpt hB (Msg.leafSalt m k ⊏ ·) hn hy
  rcases hS _ hm with hpen | hhon
  · cases hpen with
    | prove _ _ _ _ hr =>
      simp [Mpt, Mpti, SignedTerm.IsPositive] at hmpt
      exact absurd hmpt.2.1 (G.run_plain hr).not_leafSalt
    | forge _ _ _ _ _ hj =>
      simp [Mpt, Mpti, SignedTerm.IsPositive] at hmpt
      exact absurd hmpt.2.1 hj.not_leafSalt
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

/-! ### What a verifier receives -/

/-- The signatures a verifier receives are authentic: they occur in the bundle. -/
theorem received_authentic (hE : Execution G Good KP Ap B) {sigs : Msg J L} {i : Image} {j : J}
    (h : Received B sigs i j) : Authentic KP Ap sigs :=
  let ⟨_, hn⟩ := h
  fun _ _ hs hk ↦ sig_approved hE.bundle hE.inSS hk (first_mem hE.bundle hn Nat.one_pos) hs

/-! ### Refining a refinement -/

/-- A guest that runs only as `G` does has no more strands than `G`. -/
theorem Space.mono {G' : Guest J L} (runs : ∀ i w j, G'.Run i w j → G.Run i w j)
    {s : Strand J L} (h : Space G' Good KP Ap s) : Space G Good KP Ap s := by
  rcases h with h | h
  · refine .inl ?_
    cases h with
    | prove img w j i hr => exact .prove img w j i (runs _ _ _ hr)
    | forge img w j i hg hj => exact .forge img w j i hg hj
    | _ => constructor <;> assumption
  · refine .inr ?_
    cases h with
    | prover img r x j i hr h1 h2 => exact .prover img r x j i (runs _ _ _ hr) h1 h2
    | _ => constructor <;> assumption

/-- An execution with a guest that runs only as `G` does is an execution with `G`. -/
theorem Execution.mono {G' : Guest J L} (runs : ∀ i w j, G'.Run i w j → G.Run i w j)
    (hE : Execution G' Good KP Ap B) : Execution G Good KP Ap B :=
  { hE with roles := fun n hn ↦ Space.mono runs (hE.roles n hn) }

/-- **Refining a refinement**: a guest `G'` that runs only as `G` does, and a verifier
`Accepts'` that accepts only what `R`'s accepts (its inputs read by `f`), refine the
protocol for the same `Good` and `Holds`. -/
def Refinement.restrict {Stmt : Type} {Holds : J → List Stmt → Prop}
    {A : Type} (R : Refinement G Good KP Ap Holds A) {G' : Guest J L} {A' : Type} (f : A' → A)
    (Accepts' : A' → List Stmt → Msg J L → Image → J → Prop)
    (runs : ∀ i w j, G'.Run i w j → G.Run i w j)
    (accepts : ∀ a shown sigs i j, Accepts' a shown sigs i j → R.Accepts (f a) shown sigs i j) :
    Refinement G' Good KP Ap Holds A' where
  Accepts := Accepts'
  sound hE a shown sigs i j hr ha :=
    R.sound (hE.mono runs) (f a) shown sigs i j hr (accepts a shown sigs i j ha)

end MarginModel.Abstract

namespace MarginModel

export Abstract (sub_τ sub_data sub_jr sub_lists sub_sec sub_salt sub_leafSalt sub_priv sub_sig
  sub_pair sub_zk τ_eq sub_refl exists_mpt first_mem key_secret sig_approved receipt_valid
  proofs_not_sent salt_not_sent leafSalt_opened received_authentic)

end MarginModel
