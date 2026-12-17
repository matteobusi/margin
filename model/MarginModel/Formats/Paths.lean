/-
# Formats: audit paths and absence proofs are sound

`climbFrom` is RFC 9162's verification algorithm (§2.1.3.2), bottom-up and iterative;
`root` is its tree, defined top-down (§2.1.1). This file proves that they agree:

* `root_pairUp`: hashing adjacent leaves in pairs (and promoting a last odd one) keeps the
  root; so the tree can be climbed one level at a time;
* `climbFrom_eq`: RFC 9162's algorithm is that climb (`climb`), with its runs of promoted
  levels taken at once;
* `AuditPath.verifies_sound`: **an audit path that verifies proves the leaf at its
  index**, unless the inputs of the tree and of the check collide;
* `absent_sound`: **an absence proof against a strictly sorted name tree proves that no
  leaf has the name**, unless the inputs of the tree and of the proof collide;
  `envRoot_inj`: `env_root` fixes the roots and sizes the proof is checked against.

That an honest prover can always build a path is not proved (the vectors in
`Vectors.lean` check examples); soundness does not need it.
-/
import MarginModel.Formats.Hash

namespace MarginModel.Formats

variable {sha : Bytes → Digest}

/-! ## Where the tree splits -/

theorem split_eq {n m : ℕ} (h1 : 2 ^ m < n) (h2 : n ≤ 2 * 2 ^ m) : split n = 2 ^ m := by
  have hp : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ, Nat.mul_comm]
  have : Nat.log 2 (n - 1) = m :=
    (Nat.log_eq_iff (Or.inr ⟨by norm_num, by omega⟩)).mpr ⟨by omega, by omega⟩
  unfold split; rw [this]

theorem split_spec {n : ℕ} (h : 2 ≤ n) : ∃ m, split n = 2 ^ m ∧ 2 ^ m < n ∧ n ≤ 2 * 2 ^ m := by
  refine ⟨Nat.log 2 (n - 1), rfl, by have := split_lt h; exact this, ?_⟩
  have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (n - 1)
  rw [pow_succ] at this; omega

/-! ## One level at a time -/

variable (sha) in
/-- One level up: adjacent leaves hashed in pairs, a last odd one promoted. -/
def pairUp : List Digest → List Digest
  | a :: b :: l => node sha a b :: pairUp l
  | l => l

@[simp] theorem pairUp_nil : pairUp sha [] = [] := rfl
@[simp] theorem pairUp_one (a : Digest) : pairUp sha [a] = [a] := rfl
@[simp] theorem pairUp_cons_cons (a b : Digest) (l) :
    pairUp sha (a :: b :: l) = node sha a b :: pairUp sha l := rfl

theorem length_pairUp : ∀ l : List Digest, (pairUp sha l).length = (l.length + 1) / 2
  | [] | [_] => by simp
  | _ :: _ :: l => by simp [length_pairUp l]; omega

theorem pairUp_append : ∀ (l₁ l₂ : List Digest), l₁.length % 2 = 0 →
    pairUp sha (l₁ ++ l₂) = pairUp sha l₁ ++ pairUp sha l₂
  | [], _, _ => rfl
  | [_], _, h => by simp at h
  | a :: b :: l, l₂, h => by
    simp only [List.cons_append, pairUp_cons_cons, pairUp_append l l₂ (by simp at h; omega)]

theorem pairUp_pair : ∀ (l : List Digest) (j : ℕ) {a b : Digest}, l[2 * j]? = some a →
    l[2 * j + 1]? = some b → (pairUp sha l)[j]? = some (node sha a b)
  | [], _, _, _, h, _ | [_], _, _, _, _, h => by simp at h
  | x :: y :: l, 0, _, _, ha, hb => by simp_all
  | x :: y :: l, j + 1, _, _, ha, hb => by
    simp only [pairUp_cons_cons, List.getElem?_cons_succ]
    simp only [show 2 * (j + 1) = 2 * j + 1 + 1 by omega, List.getElem?_cons_succ] at ha hb
    exact pairUp_pair l j ha hb

theorem pairUp_last : ∀ (l : List Digest) (j : ℕ), l.length = 2 * j + 1 →
    (pairUp sha l)[j]? = l[2 * j]?
  | [], _, h => by simp at h
  | [_], 0, _ => rfl
  | [_], _ + 1, h => by simp at h
  | x :: y :: l, 0, h => by simp at h
  | x :: y :: l, j + 1, h => by
    simp only [pairUp_cons_cons, List.getElem?_cons_succ,
      show 2 * (j + 1) = 2 * j + 1 + 1 by omega]
    exact pairUp_last l j (by simp at h; omega)

/-- The inputs of one level's nodes. -/
def pairInputs : List Digest → Set Bytes
  | a :: b :: l => insert (nodeIn a b) (pairInputs l)
  | _ => ∅

theorem pairInputs_mem : ∀ (l : List Digest) (j : ℕ) {a b : Digest}, l[2 * j]? = some a →
    l[2 * j + 1]? = some b → nodeIn a b ∈ pairInputs l
  | [], _, _, _, h, _ | [_], _, _, _, _, h => by simp at h
  | x :: y :: l, 0, _, _, ha, hb => by simp_all [pairInputs]
  | x :: y :: l, j + 1, _, _, ha, hb => by
    simp only [show 2 * (j + 1) = 2 * j + 1 + 1 by omega, List.getElem?_cons_succ] at ha hb
    exact Set.mem_insert_of_mem _ (pairInputs_mem l j ha hb)

variable (sha) in
/-- The inputs of the tree over `l`, built bottom-up, level by level. -/
def levelInputs (l : List Digest) : Set Bytes :=
  if _ : l.length ≤ 1 then ∅ else pairInputs l ∪ levelInputs (pairUp sha l)
termination_by l.length
decreasing_by rw [length_pairUp]; omega

theorem levelInputs_up {l : List Digest} (h : 2 ≤ l.length) :
    levelInputs sha l = pairInputs l ∪ levelInputs sha (pairUp sha l) := by
  rw [levelInputs]; simp [show ¬ l.length ≤ 1 by omega]

/-- **Pairing keeps the root:** RFC 9162's tree, defined by splitting at the largest power
of two, is also built bottom-up, level by level. -/
theorem root_pairUp : ∀ l : List Digest, 2 ≤ l.length → root sha (pairUp sha l) = root sha l
  | l, hl => by
    obtain ⟨m, hk, h1, h2⟩ := split_spec hl
    rcases m with _ | m
    · -- two leaves
      match l, hl, h2 with
      | [a, b], _, _ =>
        have hs : split 2 = 1 := by decide
        simp [root.eq_1 sha [a, b], root.eq_1 sha [node sha a b], root.eq_1 sha [a],
          root.eq_1 sha [b], hs]
      | _ :: _ :: _ :: _, _, h2 => simp at h2
    · have hk2 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ, Nat.mul_comm]
      have hm := Nat.one_le_two_pow (n := m)
      set k := 2 ^ (m + 1)
      have hsplit : l = l.take k ++ l.drop k := (List.take_append_drop k l).symm
      have hlt : (l.take k).length = k := by simp; omega
      have hpl : pairUp sha l = pairUp sha (l.take k) ++ pairUp sha (l.drop k) := by
        conv_lhs => rw [hsplit]
        exact pairUp_append _ _ (by rw [hlt]; omega)
      have hlen : (pairUp sha l).length = (l.length + 1) / 2 := length_pairUp l
      have hlen1 : (pairUp sha (l.take k)).length = 2 ^ m := by
        rw [length_pairUp, hlt]; omega
      have hs' : split (pairUp sha l).length = 2 ^ m := split_eq (by omega) (by omega)
      rw [root.eq_1 sha (pairUp sha l), dite_eq_right_of_eq_false (eq_false (by omega)), hs', root.eq_1 sha l,
        dite_eq_right_of_eq_false (eq_false (by omega)), hk]
      congr 1
      · rw [hpl, List.take_left' hlen1, root_pairUp _ (by omega)]
      · rw [hpl, List.drop_left' hlen1]
        by_cases hd : 2 ≤ (l.drop k).length
        · exact root_pairUp _ hd
        · match hx : l.drop k, hd with
          | [], _ => simp at hx; omega
          | [_], _ => rfl
          | _ :: _ :: _, hd => simp at hd
termination_by l => l.length
decreasing_by all_goals simp; omega

variable (sha) in
/-- RFC 9162's verification, one level at a time: at index `fn` of a level whose last
index is `sn`, an odd index has its sibling on the left, a last even index is promoted
alone, any other has its sibling on the right. -/
def climb (fn sn : ℕ) (r : Digest) (ps : List Digest) : Option Digest :=
  if _ : sn = 0 then (if ps = [] then some r else none)
  else if fn % 2 = 0 ∧ fn = sn then climb (fn / 2) (sn / 2) r ps
  else match ps with
    | [] => none
    | p :: ps =>
      if fn % 2 = 1 then climb (fn / 2) (sn / 2) (node sha p r) ps
      else climb (fn / 2) (sn / 2) (node sha r p) ps
termination_by sn
decreasing_by all_goals omega

variable (sha) in
/-- The inputs of the nodes a climb hashes. -/
def climbInputs (fn sn : ℕ) (r : Digest) (ps : List Digest) : Set Bytes :=
  if _ : sn = 0 then ∅
  else if fn % 2 = 0 ∧ fn = sn then climbInputs (fn / 2) (sn / 2) r ps
  else match ps with
    | [] => ∅
    | p :: ps =>
      if fn % 2 = 1 then insert (nodeIn p r) (climbInputs (fn / 2) (sn / 2) (node sha p r) ps)
      else insert (nodeIn r p) (climbInputs (fn / 2) (sn / 2) (node sha r p) ps)
termination_by sn
decreasing_by all_goals omega

/-- The inputs an audit path's check hashes, for leaf hash `h` in a tree of `n` leaves. -/
def AuditPath.inputs (sha : Bytes → Digest) (p : AuditPath) (n : ℕ) (h : Digest) : Set Bytes :=
  climbInputs sha p.index (n - 1) h p.siblings

theorem climb_nil (fn sn : ℕ) (r : Digest) :
    climb sha fn sn r [] = if sn = 0 then some r else none := by
  induction sn using Nat.strong_induction_on generalizing fn with
  | _ sn ih =>
    rw [climb]
    by_cases h0 : sn = 0
    · simp [h0]
    · simp only [h0, dite_false, ite_false]
      split_ifs with h
      · rw [ih _ (by omega)]; simp; omega
      · rfl

theorem climb_shift (fn : ℕ) (r p : Digest) (ps : List Digest) (h0 : fn ≠ 0) :
    climb sha fn fn r (p :: ps) =
      climb sha ((shiftZeros fn fn).1 / 2) ((shiftZeros fn fn).2 / 2) (node sha p r) ps := by
  induction fn using Nat.strong_induction_on with
  | _ fn ih =>
    obtain ⟨f, rfl⟩ : ∃ f, fn = f + 1 := ⟨fn - 1, by omega⟩
    rw [climb, dite_eq_right_of_eq_false (eq_false h0), shiftZeros]
    by_cases hodd : (f + 1) % 2 = 1
    · simp [hodd]
    · simp only [show (f + 1) % 2 = 0 by omega, true_and, ite_true]
      exact ih _ (by omega) (by omega)

/-- **RFC 9162's algorithm is the level-by-level climb.** -/
theorem climbFrom_eq : ∀ (ps : List Digest) (fn sn : ℕ) (r : Digest),
    climbFrom sha fn sn r ps = climb sha fn sn r ps
  | [], fn, sn, r => by rw [climb_nil, climbFrom]
  | p :: ps, fn, sn, r => by
    rw [climbFrom]
    by_cases h0 : sn = 0
    · simp [h0, climb]
    · simp only [h0, ite_false]
      by_cases hodd : fn % 2 = 1
      · have hs : shiftZeros fn sn = (fn, sn) := by
          obtain ⟨f, rfl⟩ : ∃ f, fn = f + 1 := ⟨fn - 1, by omega⟩
          simp [shiftZeros, hodd]
        rw [climb, dite_eq_right_of_eq_false (eq_false h0)]
        simp only [hodd, true_or, ite_true, hs]
        exact climbFrom_eq ps _ _ _
      · by_cases he : fn = sn
        · subst he
          simp only [or_true, ite_true]
          rw [climb_shift _ _ _ _ h0]
          exact climbFrom_eq ps _ _ _
        · rw [climb, dite_eq_right_of_eq_false (eq_false h0)]
          simp only [hodd, he, or_self, ite_false, and_false]
          exact climbFrom_eq ps _ _ _

/-- The climb is sound: a path that takes leaf hash `h` at index `i` to the root of `l`
(whose last index is `sn`) proves `l[i] = h`, unless the inputs of `l`'s tree and of the
climb collide. -/
theorem climb_sound (sn : ℕ) : ∀ (l : List Digest), l.length = sn + 1 → ∀ (i : ℕ) (h : Digest)
    (ps : List Digest), i ≤ sn → climb sha i sn h ps = some (root sha l) →
    l[i]? = some h ∨ CollisionIn sha (levelInputs sha l ∪ climbInputs sha i sn h ps) := by
  induction sn using Nat.strong_induction_on with
  | _ sn ih =>
    intro l hl i h ps hi hc
    rw [climb.eq_def] at hc
    by_cases h0 : sn = 0
    · subst h0
      obtain ⟨a, rfl⟩ : ∃ a, l = [a] := by
        match l, hl with | [a], _ => exact ⟨a, rfl⟩
      have : i = 0 := by omega
      subst this
      simp only [dite_true] at hc
      split_ifs at hc
      simp [root.eq_1 sha [a]] at hc ⊢
      exact .inl hc.symm
    · simp only [h0, dite_false] at hc
      have hl2 : 2 ≤ l.length := by omega
      rw [← root_pairUp l hl2] at hc
      have hpl : (pairUp sha l).length = sn / 2 + 1 := by rw [length_pairUp]; omega
      have hb : ∀ k (hk : k < l.length), l[k]? = some l[k] := fun k hk ↦ List.getElem?_eq_getElem hk
      rw [levelInputs_up hl2, climbInputs.eq_def, dif_neg h0]
      split_ifs at hc ⊢ with hp hodd
      · -- the last index, even: promoted
        rcases ih (sn / 2) (by omega) _ hpl (i / 2) h ps (by omega) hc with hx | hx
        · rw [pairUp_last l (i / 2) (by omega)] at hx
          left; rw [← hx]; congr 1; omega
        · exact .inr (hx.mono fun z hz ↦ by simp only [Set.mem_union] at hz ⊢; tauto)
      · -- odd: the sibling is on the left
        match ps, hc with
        | p :: ps, hc =>
          simp only [hodd, ite_true]
          rcases ih (sn / 2) (by omega) _ hpl (i / 2) _ ps (by omega) hc with hx | hx
          · rw [pairUp_pair l (i / 2) (hb (2 * (i / 2)) (by omega))
              (hb (2 * (i / 2) + 1) (by omega))] at hx
            rcases node_inj (Option.some.inj hx) with ⟨-, he⟩ | hx
            · left; rw [show i = 2 * (i / 2) + 1 by omega, hb _ (by omega), he]
            · exact .inr (hx.of_pair (.inl (.inl (pairInputs_mem l (i / 2)
                (hb _ (by omega)) (hb _ (by omega))))) (.inr (.inl rfl)))
          · exact .inr (hx.mono fun z hz ↦ by
              simp only [Set.mem_union, Set.mem_insert_iff] at hz ⊢; tauto)
      · -- even, not last: the sibling is on the right
        match ps, hc with
        | p :: ps, hc =>
          simp only [hodd, ite_false]
          rcases ih (sn / 2) (by omega) _ hpl (i / 2) _ ps (by omega) hc with hx | hx
          · rw [pairUp_pair l (i / 2) (hb (2 * (i / 2)) (by omega))
              (hb (2 * (i / 2) + 1) (by omega))] at hx
            rcases node_inj (Option.some.inj hx) with ⟨he, -⟩ | hx
            · left; rw [show i = 2 * (i / 2) by omega, hb _ (by omega), he]
            · exact .inr (hx.of_pair (.inl (.inl (pairInputs_mem l (i / 2)
                (hb _ (by omega)) (hb _ (by omega))))) (.inr (.inl rfl)))
          · exact .inr (hx.mono fun z hz ↦ by
              simp only [Set.mem_union, Set.mem_insert_iff] at hz ⊢; tauto)

/-- **An audit path that verifies proves its leaf:** if path `p` takes leaf hash `h` to
the root of `l`, with `l`'s size, then `h` is `l`'s leaf at `p`'s index, unless the
inputs of `l`'s tree and of the path's check collide. -/
theorem AuditPath.verifies_sound {l : List Digest} {p : AuditPath} {h : Digest}
    (hv : p.verifies sha (root sha l) l.length h) :
    l[p.index]? = some h ∨ CollisionIn sha (levelInputs sha l ∪ p.inputs sha l.length h) := by
  obtain ⟨-, hi, hc⟩ := hv
  rw [climbFrom_eq] at hc
  exact climb_sound (l.length - 1) l (by omega) _ _ _ (by omega) hc

/-! ## Absence -/

theorem Digest.lt_trans {a b c : Digest} (h : Digest.lt a b) (h' : Digest.lt b c) :
    Digest.lt a c := List.lt_trans (α := UInt8) h h'

theorem Digest.lt_irrefl (a : Digest) : ¬ Digest.lt a a := List.lt_irrefl (α := UInt8) a.1

/-- The input of a name-tree leaf. -/
def nameLeafIn (x : Digest × Digest) : Bytes := hashIn "ce1/leaf/env-name" (enc x.1 ++ enc x.2)

theorem nameLeafHash_inj {x y : Digest × Digest} (h : nameLeafHash sha x = nameLeafHash sha y) :
    x = y ∨ CollisionIn sha {nameLeafIn x, nameLeafIn y} := by
  rcases hashOf_eq h with ⟨-, h⟩ | h
  · left; simp only [enc_append_eq, enc_eq] at h; exact Prod.ext h.1 h.2
  · exact .inr h

variable (sha) in
/-- The inputs of a name tree over `ls`: its leaves and its nodes. -/
def nameTreeInputs (ls : List (Digest × Digest)) : Set Bytes :=
  {x | ∃ y ∈ ls, x = nameLeafIn y} ∪ levelInputs sha (ls.map (nameLeafHash sha))

variable (sha) in
/-- The inputs an absence proof's check hashes, in a tree of `n` leaves. -/
def absentInputs (n : ℕ) (lo hi : Option NameLeaf) : Set Bytes :=
  {x | ∃ l, (lo = some l ∨ hi = some l) ∧ (x = nameLeafIn (l.nameHash, l.keyHash) ∨
    x ∈ l.path.inputs sha n (nameLeafHash sha (l.nameHash, l.keyHash)))}

/-- In a strictly sorted list, an element is below every later one. -/
theorem sorted_lt {ks : List Digest} (hs : ks.Pairwise Digest.lt) {i j : ℕ} (hij : i < j)
    {a b : Digest} (ha : ks[i]? = some a) (hb : ks[j]? = some b) : Digest.lt a b := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp ha
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hb
  exact List.pairwise_iff_getElem.mp hs i j hi hj hij

/-- **Absence proofs are sound:** an absence proof of name hash `h`, checked against the
root and size of a name tree whose name hashes are strictly sorted, proves that no leaf
has name hash `h`, unless the inputs of the tree and of the proof collide. (A4: the name
tree of a listed environment is strictly sorted and lists exactly the names it defines.) -/
theorem absent_sound {ls : List (Digest × Digest)} (hs : (ls.map Prod.fst).Pairwise Digest.lt)
    {h : Digest} {lo hi : Option NameLeaf}
    (ha : Absent sha (root sha (ls.map (nameLeafHash sha))) ls.length h lo hi) :
    (∀ x ∈ ls, x.1 ≠ h) ∨
      CollisionIn sha (nameTreeInputs sha ls ∪ absentInputs sha ls.length lo hi) := by
  -- A leaf of the proof is the tree's leaf at its index.
  have at_index : ∀ l : NameLeaf, (lo = some l ∨ hi = some l) →
      l.path.verifies sha (root sha (ls.map (nameLeafHash sha)))
      ls.length (nameLeafHash sha (l.nameHash, l.keyHash)) →
      (ls.map Prod.fst)[l.path.index]? = some l.nameHash ∨
        CollisionIn sha (nameTreeInputs sha ls ∪ absentInputs sha ls.length lo hi) := by
    intro l hl hv
    rcases AuditPath.verifies_sound (l := ls.map (nameLeafHash sha)) (by simpa using hv)
      with hx | hx
    · rw [List.getElem?_map] at hx
      obtain ⟨x, hx1, hx2⟩ := Option.map_eq_some_iff.mp hx
      rcases nameLeafHash_inj hx2 with rfl | hc
      · left; simp [hx1]
      · exact .inr (hc.of_pair (.inl (.inl ⟨x, List.mem_of_getElem? hx1, rfl⟩))
          (.inr ⟨l, hl, .inl rfl⟩))
    · refine .inr (hx.mono fun z hz ↦ ?_)
      rcases hz with hz | hz
      · exact .inl (.inr (by simpa using hz))
      · exact .inr ⟨l, hl, .inr (by simpa using hz)⟩
  -- Every name hash of the tree, at index `j`, is at some index of `ls.map fst`.
  have mem_index : ∀ x ∈ ls, ∃ j, (ls.map Prod.fst)[j]? = some x.1 ∧ j < ls.length := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    exact ⟨j, by simp [hj], hj⟩
  have ne_of_lt : ∀ {a b : Digest}, Digest.lt a b → a ≠ b := fun h e ↦ Digest.lt_irrefl _ (e ▸ h)
  have below : ∀ {i j : ℕ} {a b : Digest}, j ≤ i → (ls.map Prod.fst)[i]? = some a →
      (ls.map Prod.fst)[j]? = some b → Digest.lt a h → b ≠ h := by
    intro i j a b hji ha hb hah
    rcases Nat.lt_or_eq_of_le hji with hlt | rfl
    · exact ne_of_lt (Digest.lt_trans (sorted_lt hs hlt hb ha) hah)
    · rw [ha] at hb; cases hb; exact ne_of_lt hah
  have above : ∀ {i j : ℕ} {a b : Digest}, i ≤ j → (ls.map Prod.fst)[i]? = some a →
      (ls.map Prod.fst)[j]? = some b → Digest.lt h a → b ≠ h := by
    intro i j a b hij ha hb hha
    rcases Nat.lt_or_eq_of_le hij with hlt | rfl
    · exact (ne_of_lt (Digest.lt_trans hha (sorted_lt hs hlt ha hb))).symm
    · rw [ha] at hb; cases hb; exact (ne_of_lt hha).symm
  match lo, hi, ha with
  | some a, some b, ⟨oka, okb, hidx, hla, hlb⟩ =>
    rcases at_index a (.inl rfl) oka with hA | hc
    · rcases at_index b (.inr rfl) okb with hB | hc
      · left; intro x hx
        obtain ⟨j, hj, -⟩ := mem_index x hx
        by_cases hji : j ≤ a.path.index
        · exact below hji hA hj hla
        · exact above (by omega) hB hj hlb
      · exact .inr hc
    · exact .inr hc
  | none, some b, ⟨okb, hidx, hlb⟩ =>
    rcases at_index b (.inr rfl) okb with hB | hc
    · left; intro x hx
      obtain ⟨j, hj, -⟩ := mem_index x hx
      exact above (by omega) hB hj hlb
    · exact .inr hc
  | some a, none, ⟨oka, hidx, hla⟩ =>
    rcases at_index a (.inl rfl) oka with hA | hc
    · left; intro x hx
      obtain ⟨j, hj, hjl⟩ := mem_index x hx
      exact below (by omega) hA hj hla
    · exact .inr hc
  | none, none, ⟨hn, _⟩ =>
    left; intro x hx; simp [List.length_eq_zero_iff.mp hn] at hx

/-- `env_root` fixes both trees' roots and sizes, unless the two inputs collide: so a
run's `decl_root`, `name_root` and counts, checked against a listed `env_root`, are the
environment's. -/
theorem envRoot_inj {a b a' b' : Digest} {n m n' m' : ℕ}
    (h : envRoot sha a n b m = envRoot sha a' n' b' m') :
    (a = a' ∧ n = n' ∧ b = b' ∧ m = m') ∨ CollisionIn sha
      {hashIn "ce1/env-root" (enc a ++ enc n ++ enc b ++ enc m),
       hashIn "ce1/env-root" (enc a' ++ enc n' ++ enc b' ++ enc m')} := by
  rcases hashOf_eq h with ⟨-, h⟩ | h
  · left; simpa [List.append_assoc] using h
  · exact .inr h

end MarginModel.Formats
