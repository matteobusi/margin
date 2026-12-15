/-
Margin's protocol as a strand space, on top of StrandsLean: the generic layer.

The zero-knowledge receipt is a symbolic primitive `zk i j` ("image `i` committed journal
`j`"), whose subterms are the journal but never the witness.
-/
import StrandsLean.Common.MinimalMPT
import StrandsLean.Common.EmbeddedTraceStrands
import StrandsLean.Common.StrandsTactics
import MarginModel.Types

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace MarginModel

open StrandsLean Node Bundle

/-! ### Messages -/

/-- Messages. Principals, images, hash values and other data are natural numbers. -/
inductive Msg where
  /-- The void term (never in a trace). -/
  | τ : Msg
  /-- Public data: hash values, names, image IDs. The penetrator can say any of them. -/
  | data : ℕ → Msg
  /-- A journal (bytes). -/
  | jr : Journal → Msg
  /-- Trust lists (bytes). -/
  | lists : TrustLists → Msg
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
  deriving DecidableEq

/-- Subterms. The witness of a receipt is not a subterm: this is zero knowledge. -/
def Subterm (a : Msg) : Msg → Prop
  | .sig k m => a = .sig k m ∨ Subterm a m
  | .pair g h => a = .pair g h ∨ Subterm a g ∨ Subterm a h
  | .zk i j => a = .zk i j ∨ Subterm a j
  | b => a = b

instance instDecidableSubterm (a : Msg) : (b : Msg) → Decidable (Subterm a b)
  | .τ | .data _ | .jr _ | .lists _ | .sec _ | .priv _ => inferInstanceAs (Decidable (a = _))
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
variable {a g h m j : Msg} {d x k i : ℕ} {J : Journal} {L : TrustLists}
@[simp, term_simps] theorem sub_τ : a ⊏ Msg.τ ↔ a = .τ := Iff.rfl
@[simp, term_simps] theorem sub_data : a ⊏ Msg.data d ↔ a = .data d := Iff.rfl
@[simp, term_simps] theorem sub_jr : a ⊏ Msg.jr J ↔ a = .jr J := Iff.rfl
@[simp, term_simps] theorem sub_lists : a ⊏ Msg.lists L ↔ a = .lists L := Iff.rfl
@[simp, term_simps] theorem sub_sec : a ⊏ Msg.sec x ↔ a = .sec x := Iff.rfl
@[simp, term_simps] theorem sub_priv : a ⊏ Msg.priv k ↔ a = .priv k := Iff.rfl
@[simp, term_simps] theorem sub_sig : a ⊏ Msg.sig k m ↔ a = .sig k m ∨ a ⊏ m := Iff.rfl
@[simp, term_simps] theorem sub_pair : a ⊏ Msg.pair g h ↔ a = .pair g h ∨ a ⊏ g ∨ a ⊏ h :=
  Iff.rfl
@[simp, term_simps] theorem sub_zk : a ⊏ Msg.zk i j ↔ a = .zk i j ∨ a ⊏ j := Iff.rfl
@[simp, term_simps] theorem τ_eq : (TermSig.τ : Msg) = Msg.τ := rfl
end SubtermLemmas

theorem sub_refl (a : Msg) : a ⊏ a := by cases a <;> simp

/-- Plain data: what journals and trust lists are made of (bytes). -/
def Plain : Msg → Prop
  | .data _ | .jr _ | .lists _ => True
  | .pair g h => Plain g ∧ Plain h
  | _ => False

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

/-! ### Guests

A guest is a relation `Run i w j`: "image `i` on witness `w` commits `j`". Any image may be
run, including the attacker's own: the only fact about all of them is that a journal is
bytes. `Protocol.lean` defines what Margin's image checks. -/

structure Guest where
  /-- Image `i`, run on witness `w`, commits journal `j`. -/
  Run : ℕ → Msg → Msg → Prop
  /-- A journal is plain data. -/
  run_plain : ∀ {i w j}, Run i w j → Plain j

variable (G : Guest)

/-! ### Roles -/

/-- Penetrator strands. `KP a`: the key of `a` is compromised. The penetrator can say any
data, journal or trust list, and prove any statement it has a witness for (`prove`). -/
inductive Pen (KP : ℕ → Prop) : Strand → Prop
  | data (d i : ℕ) : Pen KP (i, [⊕ .data d])
  | jr (J : Journal) (i : ℕ) : Pen KP (i, [⊕ .jr J])
  | lists (L : TrustLists) (i : ℕ) : Pen KP (i, [⊕ .lists L])
  | flush (g : Msg) (i : ℕ) : Pen KP (i, [⊖ g])
  | tee (g : Msg) (i : ℕ) : Pen KP (i, [⊖ g, ⊕ g, ⊕ g])
  | cat (g h : Msg) (i : ℕ) : Pen KP (i, [⊖ g, ⊖ h, ⊕ .pair g h])
  | sep (g h : Msg) (i : ℕ) : Pen KP (i, [⊖ .pair g h, ⊕ g, ⊕ h])
  | key (a i : ℕ) : KP a → Pen KP (i, [⊕ .priv a])
  | sign (a : ℕ) (m : Msg) (i : ℕ) : Pen KP (i, [⊖ .priv a, ⊖ m, ⊕ .sig a m])
  | unsign (a : ℕ) (m : Msg) (i : ℕ) : Pen KP (i, [⊖ .sig a m, ⊕ m])
  | journal (img : ℕ) (j : Msg) (i : ℕ) : Pen KP (i, [⊖ .zk img j, ⊕ j])
  | prove (img : ℕ) (w j : Msg) (i : ℕ) : G.Run img w j → Pen KP (i, [⊖ w, ⊕ .zk img j])

/-- Honest strands. `Ap a m`: principal `a` decides to sign `m` (an owner approves a
journal, a list signer signs trust lists).

The honest prover's witness is `pair r x`: `r` (the dependency receipts and approvals it
was sent) comes from the network; `x` (proofs, approvals given to it directly) stays
private. It holds only genuine approvals and no receipts in `x`. The verifier receives the
signed trust lists and a receipt; what it checks is in `Verifier.lean`. -/
inductive Honest (Ap : ℕ → Msg → Prop) : Strand → Prop
  | approve (a : ℕ) (m : Msg) (i : ℕ) : Ap a m → Honest Ap (i, [⊖ m, ⊕ .sig a m])
  | prover (img : ℕ) (r x j : Msg) (i : ℕ) :
      G.Run img (.pair r x) j →
      (∀ a m, Msg.sig a m ⊏ x → Ap a m) →
      (∀ i' d, ¬ Msg.zk i' d ⊏ x) →
      Honest Ap (i, [⊖ r, ⊕ .zk img j])
  | verifier (sigs : Msg) (img : ℕ) (j : Msg) (i : ℕ) :
      Honest Ap (i, [⊖ sigs, ⊖ .zk img j])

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

variable {G} {KP : ℕ → Prop} {Ap : ℕ → Msg → Prop} {B : Bundle Strand}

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

/-! ### P1, P2, P4: receipts are valid -/

/-- A journal is valid for image `i`: some witness `w` makes `i` commit it; every
signature in `w` by an uncompromised principal was approved by it; and every receipt in
`w` (with the same image) is valid too. -/
inductive Valid (G : Guest) (KP : ℕ → Prop) (Ap : ℕ → Msg → Prop) (i : ℕ) : Msg → Prop
  | mk (w j : Msg) : G.Run i w j → (∀ a m, Msg.sig a m ⊏ w → ¬ KP a → Ap a m) →
      (∀ d, Msg.zk i d ⊏ w → Valid G KP Ap i d) → Valid G KP Ap i j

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
