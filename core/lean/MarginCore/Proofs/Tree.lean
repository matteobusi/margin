/-
# Proofs: the core's Merkle trees

`core/src/tree.rs` against the ideal hash:

* `root_ok`: `root` computes the root of RFC 9162's tree (`treeRoot`), which is the
  model's Merkle commitment (`treeRoot_leaves`);
* `on_root_path`: a path that `on_root` accepts is a path of the model's (`HashFn.climb`);
* `on_root_index`: and it proves the leaf at its index, if the tree has the size given;
* `is_absent_ok`: an absence proof against a well-formed environment shows that it does not
  define the name.
-/
module

public import MarginCore.Proofs.Lists
public import MarginModel.Concrete.Link.Tree

@[expose] public section

namespace MarginCore

open Aeneas Aeneas.Std Result ControlFlow
open margin_core MarginModel
open MarginModel.Formats (split_spec split_eq DeclForm)

variable {N E T S D K M : Type} [DeclForm N E T] {H : host.Host S N T D K M}
  {W : Ideal N E T D K M}

/-! ## The ideal tree, one level at a time (as `Concrete/Formats/Paths.lean`) -/

theorem treeRoot_small {l : List Hash} (h : l.length ≤ 1) :
    treeRoot W l = l.head?.getD W.tree.empty := by rw [treeRoot]; simp [h]

theorem treeRoot_node {l : List Hash} (h : 2 ≤ l.length) :
    treeRoot W l = W.tree.node (treeRoot W (l.take (Formats.split l.length)))
      (treeRoot W (l.drop (Formats.split l.length))) := by
  rw [treeRoot]; simp [show ¬ l.length ≤ 1 by omega]

variable (W) in
/-- One level up: adjacent hashes in pairs, a last odd one promoted. -/
def pairUp : List Hash → List Hash
  | a :: b :: l => W.tree.node a b :: pairUp l
  | l => l

theorem length_pairUp : ∀ l : List Hash, (pairUp W l).length = (l.length + 1) / 2
  | [] | [_] => by simp [pairUp]
  | _ :: _ :: l => by simp [pairUp, length_pairUp l]; omega

theorem pairUp_append : ∀ (l₁ l₂ : List Hash), l₁.length % 2 = 0 →
    pairUp W (l₁ ++ l₂) = pairUp W l₁ ++ pairUp W l₂
  | [], _, _ => rfl
  | [_], _, h => by simp at h
  | a :: b :: l, l₂, h => by
    simp only [List.cons_append, pairUp, pairUp_append l l₂ (by simp at h; omega)]

theorem pairUp_pair : ∀ (l : List Hash) (j : ℕ) {a b : Hash}, l[2 * j]? = some a →
    l[2 * j + 1]? = some b → (pairUp W l)[j]? = some (W.tree.node a b)
  | [], _, _, _, h, _ | [_], _, _, _, _, h => by simp at h
  | x :: y :: l, 0, _, _, ha, hb => by simp_all [pairUp]
  | x :: y :: l, j + 1, _, _, ha, hb => by
    simp only [pairUp, List.getElem?_cons_succ]
    simp only [show 2 * (j + 1) = 2 * j + 1 + 1 by omega, List.getElem?_cons_succ] at ha hb
    exact pairUp_pair l j ha hb

theorem pairUp_last : ∀ (l : List Hash) (j : ℕ), l.length = 2 * j + 1 →
    (pairUp W l)[j]? = l[2 * j]?
  | [], _, h => by simp at h
  | [_], 0, _ => rfl
  | [_], _ + 1, h => by simp at h
  | x :: y :: l, 0, h => by simp at h
  | x :: y :: l, j + 1, h => by
    simp only [pairUp, List.getElem?_cons_succ, show 2 * (j + 1) = 2 * j + 1 + 1 by omega]
    exact pairUp_last l j (by simp at h; omega)

/-- **Pairing keeps the root.** -/
theorem root_pairUp : ∀ l : List Hash, 2 ≤ l.length → treeRoot W (pairUp W l) = treeRoot W l
  | l, hl => by
    obtain ⟨m, hk, h1, h2⟩ := split_spec hl
    rcases m with _ | m
    · match l, hl, h2 with
      | [a, b], _, _ =>
        have hs : Formats.split 2 = 1 := by decide
        rw [treeRoot_node (l := [a, b]) (by simp)]
        simp [pairUp, treeRoot_small, hs]
      | _ :: _ :: _ :: _, _, h2 => simp at h2
    · have hk2 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ, Nat.mul_comm]
      have hm := Nat.one_le_two_pow (n := m)
      set k := 2 ^ (m + 1)
      have hlt : (l.take k).length = k := by simp; omega
      have hpl : pairUp W l = pairUp W (l.take k) ++ pairUp W (l.drop k) := by
        conv_lhs => rw [← List.take_append_drop k l]
        exact pairUp_append _ _ (by rw [hlt]; omega)
      have hlen : (pairUp W l).length = (l.length + 1) / 2 := length_pairUp l
      have hlen1 : (pairUp W (l.take k)).length = 2 ^ m := by rw [length_pairUp, hlt]; omega
      have hs' : Formats.split (pairUp W l).length = 2 ^ m := split_eq (by omega) (by omega)
      rw [treeRoot_node (l := pairUp W l) (by omega), hs', treeRoot_node hl, hk]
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

/-- The model's Merkle commitment is `treeRoot` over the leaf hashes. -/
theorem treeRoot_leaves (ls : List (Leaf (syn N E T))) :
    (merkle W.tree).commit ls = treeRoot W (ls.map W.tree.leaf) := by
  suffices ∀ (f : ℕ) (ls : List (Leaf (syn N E T))), ls.length ≤ f + 1 →
      treeRoot W (ls.map W.tree.leaf) = W.tree.root (Tree.build f ls) from
    (this _ ls (by omega)).symm
  intro f
  induction f with
  | zero =>
    intro ls h
    match ls, h with
    | [], _ | [_], _ => simp [Tree.build, HashFn.root, treeRoot_small]
  | succ f ih =>
    intro ls h
    match ls, h with
    | [], _ | [_], _ => simp [Tree.build, HashFn.root, treeRoot_small]
    | a :: b :: r, h =>
      simp only [List.length_cons] at h
      have ⟨h1, h2⟩ := Tree.split_bounds (n := r.length + 2) (by omega)
      have hs := Link.split_eq (n := r.length + 2) (by omega)
      rw [treeRoot_node (by simp)]
      simp only [List.length_map, List.length_cons, Tree.build, HashFn.root]
      rw [← List.map_take, ← List.map_drop,
        show Formats.split (r.length + 1 + 1) = Tree.split (r.length + 2) from hs.symm,
        ih _ (by simp; omega), ih _ (by simp; omega)]

/-! ## `root` -/

theorem split_ok {n k : Usize} (hn : 2 ≤ n.val) (h : tree.split n = ok k) :
    k.val = Formats.split n.val := by
  suffices ∀ (d : ℕ) (k₀ : Usize) (m : ℕ), n.val - k₀.val = d → k₀.val = 2 ^ m → k₀.val < n.val →
      tree.split_loop n k₀ = ok k → k.val = Formats.split n.val from
    this _ 1#usize 0 rfl (by simp) (by scalar_tac) h
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro k₀ m hd hm hlt h
  unfold tree.split_loop at h
  obtain ⟨i, hi, hiv⟩ := spec_ok_exists (UScalar.sub_spec (x := n) (y := k₀) (by scalar_tac))
  rw [loop_step] at h
  simp only [tree.split_loop.body, hi, Std.bind_ok] at h
  have hpos := Nat.one_le_two_pow (n := m)
  by_cases hc : k₀ < i
  · simp only [hc, ↓reduceIte, bind_eq_ok, ok_eq_ok, reduceCtorEq, and_false, exists_false,
      false_or, ControlFlow.cont.injEq] at h
    obtain ⟨_, ⟨k₁, hk₁, rfl⟩, h⟩ := h
    obtain ⟨k₂, hk₂, hv⟩ := spec_ok_exists (UScalar.add_spec (x := k₀) (y := k₀) (by scalar_tac))
    rw [hk₁] at hk₂; obtain rfl := ok_eq_ok.1 hk₂
    exact ih _ (by omega) k₁ (m + 1) rfl (by rw [hv, hm, pow_succ]; omega) (by scalar_tac) h
  · simp only [hc, ↓reduceIte, ok_eq_ok, ControlFlow.done.injEq, reduceCtorEq, false_and,
      exists_false, or_false] at h
    subst h
    rw [hm]; exact (split_eq (by omega) (by scalar_tac)).symm

/-- **`tree::root` computes the root of RFC 9162's tree.** -/
theorem root_ok (C : Correct H W) : ∀ {l : Slice D} {r : D}, tree.root H l = ok r →
    W.digest r = treeRoot W (l.val.map W.digest) := by
  suffices ∀ (n : ℕ) (l : Slice D) (r : D), l.val.length = n → tree.root H l = ok r →
      W.digest r = treeRoot W (l.val.map W.digest) from fun {_ _} h ↦ this _ _ _ rfl h
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro l r hn h
  rw [tree.root] at h
  dsimp only at h
  split at h
  · next h0 =>
    have : l.val = [] := List.length_eq_zero_iff.1 (by scalar_tac)
    rw [C.hash_empty h, this]; simp [treeRoot_small]
  split at h
  · next h1 =>
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.1 (show l.val.length = 1 by scalar_tac)
    rw [index_ok, ha] at h
    simp at h; subst h
    rw [ha]; simp [treeRoot_small]
  · next h0 h1 =>
    have hl : 2 ≤ l.val.length := by scalar_tac
    simp only [bind_eq_ok, to_ok, from_ok] at h
    obtain ⟨k, hk, s, ⟨-, hs⟩, t, ht, s', ⟨-, hs'⟩, t', ht', h⟩ := h
    have hkv := split_ok (by simpa using hl) hk
    simp only [Slice.len_val, Slice.length] at hkv
    have h1 := Formats.split_pos l.val.length
    have h2 := Formats.split_lt hl
    rw [C.hash_node h, ih _ (by rw [hs]; simp; omega) s t rfl ht,
      ih _ (by rw [hs']; simp; omega) s' t' rfl ht',
      treeRoot_node (l := l.val.map W.digest) (by simpa using hl), hs, hs']
    simp [hkv]

/-! ## Audit paths -/

theorem sub_one_ok {i j : Usize} (h : (i - 1#usize : Result Usize) = ok j) : i.val = j.val + 1 := by
  by_cases hi : 1 ≤ i.val
  · obtain ⟨k, hk, hkv⟩ := spec_ok_exists (UScalar.sub_spec (x := i) (y := 1#usize) (by scalar_tac))
    rw [hk] at h; obtain rfl := ok_eq_ok.1 h
    scalar_tac
  · have := UScalar.sub_equiv i 1#usize
    rw [h] at this
    simp at this; omega

/-- One step of `climb`, that ends with a root. -/
theorem climb_step (C : Correct H W) {ps : Slice D} {i n u : Usize} {x r : D}
    (h : tree.climb_loop H i n ps x u = ok (some r)) :
    (n.val = 0 ∧ x = r) ∨ (n.val ≠ 0 ∧ ∃ (i' n' u' : Usize) (x' : D), i'.val = i.val / 2 ∧
      n'.val = n.val / 2 ∧ tree.climb_loop H i' n' ps x' u' = ok (some r) ∧
      ((i.val % 2 = 0 ∧ i.val = n.val ∧ x' = x) ∨
       (i.val % 2 = 1 ∧ ∃ s, W.digest x' = W.tree.node s (W.digest x)) ∨
       (i.val % 2 = 0 ∧ i.val ≠ n.val ∧ ∃ s, W.digest x' = W.tree.node (W.digest x) s))) := by
  obtain ⟨m, hm, hmv⟩ := spec_ok_exists (UScalar.rem_spec i (y := 2#usize) (by simp))
  obtain ⟨i', hi', hiv⟩ := UScalar.div_spec i (y := 2#usize) (by simp)
  obtain ⟨n', hn', hnv⟩ := UScalar.div_spec n (y := 2#usize) (by simp)
  have hiv : i'.val = i.val / 2 := by simpa using hiv
  have hnv : n'.val = n.val / 2 := by simpa using hnv
  have hmv : m.val = i.val % 2 := by simpa using hmv
  have h : _ ∨ ∃ y : Usize × Usize × D × Usize, tree.climb_loop.body H ps i n x u = ok (.cont y) ∧
      tree.climb_loop H y.1 y.2.1 ps y.2.2.1 y.2.2.2 = ok (some r) := loop_step.1 h
  simp only [tree.climb_loop.body, hm, hi', hn', Std.bind_ok, bne_iff_ne, ne_eq] at h
  by_cases h0 : n = 0#usize
  · left
    simp only [h0, not_true_eq_false, ↓reduceIte] at h
    split at h <;> simp at h
    exact ⟨by simp [h0], h⟩
  right
  refine ⟨by scalar_tac, ?_⟩
  simp only [h0, not_false_eq_true, ↓reduceIte] at h
  by_cases hodd : m = 1#usize
  · simp only [hodd, ↓reduceIte] at h
    split at h
    · simp at h
    · simp only [bind_eq_ok, ok_eq_ok, reduceCtorEq, and_false, exists_false, false_or,
        ControlFlow.cont.injEq] at h
      obtain ⟨_, ⟨x', ⟨t, -, hx'⟩, u', -, rfl⟩, h⟩ := h
      exact ⟨i', n', u', x', hiv, hnv, h, .inr (.inl ⟨by scalar_tac, _, C.hash_node hx'⟩)⟩
  · simp only [hodd, ↓reduceIte] at h
    have heven : i.val % 2 = 0 := by scalar_tac
    by_cases he : i = n
    · simp only [he, not_true_eq_false, ↓reduceIte, ok_eq_ok, reduceCtorEq, false_or,
        ControlFlow.cont.injEq, exists_eq_left'] at h
      exact ⟨i', n', u, x, hiv, hnv, h, .inl ⟨heven, by rw [he], rfl⟩⟩
    · simp only [he, not_false_eq_true, ↓reduceIte] at h
      split at h
      · simp at h
      · simp only [bind_eq_ok, ok_eq_ok, reduceCtorEq, and_false, exists_false, false_or,
          ControlFlow.cont.injEq] at h
        obtain ⟨_, ⟨x', ⟨t, -, hx'⟩, u', -, rfl⟩, h⟩ := h
        exact ⟨i', n', u', x', hiv, hnv, h, .inr (.inr ⟨heven, fun h ↦ he (usize_ext h), _,
          C.hash_node hx'⟩)⟩

theorem climb_append (F : HashFn (syn N E T)) (x : Hash) : ∀ (p q : MarginModel.Path),
    F.climb (p ++ q) x = F.climb p (F.climb q x)
  | [], _ => rfl
  | (true, _) :: p, q => by simp [HashFn.climb, climb_append F x p q]
  | (false, _) :: p, q => by simp [HashFn.climb, climb_append F x p q]

theorem climb_path (C : Correct H W) {ps : Slice D} {r : D} : ∀ (k : ℕ) (i n u : Usize) (x : D),
    n.val = k → tree.climb_loop H i n ps x u = ok (some r) →
    ∃ p, W.tree.climb p (W.digest x) = W.digest r := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro i n u x hk h
  rcases climb_step C h with ⟨-, rfl⟩ | ⟨h0, i', n', u', x', -, hn, h', hx⟩
  · exact ⟨[], rfl⟩
  obtain ⟨p, hp⟩ := ih _ (by omega) i' n' u' x' rfl h'
  rcases hx with ⟨-, -, rfl⟩ | ⟨-, s, hs⟩ | ⟨-, -, s, hs⟩
  · exact ⟨p, hp⟩
  · exact ⟨p ++ [(true, s)], by rw [climb_append]; simpa [HashFn.climb, hs] using hp⟩
  · exact ⟨p ++ [(false, s)], by rw [climb_append]; simpa [HashFn.climb, hs] using hp⟩

theorem climb_index (C : Correct H W) {ps : Slice D} {r : D} : ∀ (k : ℕ) (i n u : Usize) (x : D)
    (l : List Hash), n.val = k → tree.climb_loop H i n ps x u = ok (some r) →
    l.length = n.val + 1 → i.val ≤ n.val → treeRoot W l = W.digest r →
    l[i.val]? = some (W.digest x) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro i n u x l hk h hl hi hr
  rcases climb_step C h with ⟨h0, rfl⟩ | ⟨h0, i', n', u', x', hi', hn, h', hx⟩
  · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 (show l.length = 1 by omega)
    rw [show i.val = 0 by omega]
    simpa [treeRoot_small] using hr
  have := ih _ (by omega) i' n' u' x' (pairUp W l) rfl h' (by rw [length_pairUp]; omega) (by omega)
    (by rw [root_pairUp l (by omega), hr])
  have hb : ∀ k (hk : k < l.length), l[k]? = some l[k] := fun k hk ↦ List.getElem?_eq_getElem hk
  rw [hi'] at this
  rcases hx with ⟨h2, he, rfl⟩ | ⟨h2, s, hs⟩ | ⟨h2, he, s, hs⟩
  · rw [pairUp_last l _ (by omega)] at this
    rw [← this]; congr 1; omega
  · rw [pairUp_pair l _ (hb (2 * (i.val / 2)) (by omega)) (hb (2 * (i.val / 2) + 1) (by omega)), hs] at this
    have := (W.tree.node_inj (Option.some.inj this)).2
    rw [← this, ← hb (2 * (i.val / 2) + 1) (by omega)]; congr 1; omega
  · rw [pairUp_pair l _ (hb (2 * (i.val / 2)) (by omega)) (hb (2 * (i.val / 2) + 1) (by omega)), hs] at this
    have := (W.tree.node_inj (Option.some.inj this)).1
    rw [← this, ← hb (2 * (i.val / 2)) (by omega)]; congr 1; omega

theorem on_root_climb (C : Correct H W) {rt leaf : D} {n : Usize} {p : data.Path D}
    (h : tree.on_root H rt n leaf p = ok true) : p.index.val < n.val ∧ ∃ m : Usize,
      m.val + 1 = n.val ∧ tree.climb_loop H p.index m p.siblings.deref leaf 0#usize = ok (some rt) := by
  unfold tree.on_root at h
  split at h
  · next hi =>
    have hi : p.index.val < n.val := by scalar_tac
    obtain ⟨m, hm, hmv⟩ := spec_ok_exists (UScalar.sub_spec (x := n) (y := 1#usize) (by scalar_tac))
    simp only [hm, Std.bind_ok, bind_eq_ok] at h
    obtain ⟨o, ho, h⟩ := h
    cases o with
    | none => simp at h
    | some r => exact ⟨hi, m, by scalar_tac, (C.digest_eq h).1 rfl ▸ ho⟩
  · simp at h

/-- **A path that `on_root` accepts is a path of the model's.** -/
theorem on_root_path (C : Correct H W) {rt leaf : D} {n : Usize} {p : data.Path D}
    (h : tree.on_root H rt n leaf p = ok true) :
    ∃ q, W.tree.climb q (W.digest leaf) = W.digest rt :=
  let ⟨_, _, _, h⟩ := on_root_climb C h
  climb_path C _ _ _ _ _ rfl h

/-- **It proves the leaf at its index**, in a tree with the size given. -/
theorem on_root_index (C : Correct H W) {rt leaf : D} {n : Usize} {p : data.Path D} {l : List Hash}
    (h : tree.on_root H rt n leaf p = ok true) (hr : treeRoot W l = W.digest rt)
    (hl : l.length = n.val) : l[p.index.val]? = some (W.digest leaf) :=
  let ⟨hi, _, hm, h⟩ := on_root_climb C h
  climb_index C _ _ _ _ _ l rfl h (by omega) (by omega) hr

/-! ## Absence proofs -/

theorem sorted_lt {ks : List Hash} (hs : ks.Pairwise (· < ·)) {i j : ℕ} (hij : i < j)
    {a b : Hash} (ha : ks[i]? = some a) (hb : ks[j]? = some b) : a < b := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp ha
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hb
  exact List.pairwise_iff_getElem.mp hs i j hi hj hij

/-- **Absence proofs are sound**: one that `is_absent` accepts against the trees of a
well-formed environment shows that no name tree leaf has hash `h`. -/
theorem is_absent_ok (C : Correct H W) {env : data.EnvTrees D} {h : D} {p : data.Absence D}
    {ls : List (Hash × Hash)} (hs : (ls.map Prod.fst).Pairwise (· < ·))
    (hr : treeRoot W (ls.map fun p ↦ W.envName p.1 p.2) = W.digest env.names)
    (hl : ls.length = env.name_count.val) (hp : tree.is_absent H env h p = ok true) :
    W.digest h ∉ ls.map Prod.fst := by
  have leaf : ∀ l : data.NameLeaf D, tree.has_name_leaf H env l = ok true →
      (ls.map Prod.fst)[l.path.index.val]? = some (W.digest l.name) := by
    intro l h
    unfold tree.has_name_leaf at h
    obtain ⟨x, hx, h⟩ := bind_eq_ok.1 h
    have := on_root_index C h hr (by simpa using hl)
    rw [List.getElem?_map] at this ⊢
    obtain ⟨y, hy, he⟩ := Option.map_eq_some_iff.1 this
    rw [C.hash_env_name hx] at he
    rw [hy]; simp [(W.envName_inj he).1]
  intro hmem
  obtain ⟨k, hk, hkv⟩ := List.getElem_of_mem hmem
  have hk' : (ls.map Prod.fst)[k]? = some (W.digest h) := by rw [List.getElem?_eq_getElem hk, hkv]
  have below : ∀ {i : ℕ} {a : Hash}, (ls.map Prod.fst)[i]? = some a → a < W.digest h → i < k := by
    intro i a ha hlt
    by_contra hc
    rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hc) with rfl | hc
    · rw [ha] at hk'; cases hk'; exact lt_irrefl _ hlt
    · exact lt_asymm hlt (sorted_lt hs hc hk' ha)
  have above : ∀ {i : ℕ} {a : Hash}, (ls.map Prod.fst)[i]? = some a → W.digest h < a → k < i := by
    intro i a ha hlt
    by_contra hc
    rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hc) with rfl | hc
    · rw [ha] at hk'; cases hk'; exact lt_irrefl _ hlt
    · exact lt_asymm hlt (sorted_lt hs hc ha hk')
  have hklt : k < env.name_count.val := by simpa [hl] using hk
  unfold tree.is_absent at hp
  cases p with
  | Between a b =>
    simp only [and_ok] at hp
    obtain ⟨ha, hb, hp⟩ := hp
    obtain ⟨i, hi, hp⟩ := bind_eq_ok.1 hp
    simp only [ite_ok, and_ok] at hp
    obtain ⟨rfl, h1, h2⟩ := hp
    have h1 := below (leaf a ha) (C.digest_lt h1)
    have h2 := above (leaf b hb) (C.digest_lt h2)
    have := sub_one_ok hi
    omega
  | BelowFirst b =>
    simp only [and_ok, ite_ok] at hp
    obtain ⟨hb, hi, hp⟩ := hp
    have h2 := above (leaf b hb) (C.digest_lt hp)
    simp [hi] at h2
  | AboveLast a =>
    simp only [and_ok] at hp
    obtain ⟨ha, hp⟩ := hp
    obtain ⟨i, hi, hp⟩ := bind_eq_ok.1 hp
    simp only [ite_ok] at hp
    obtain ⟨rfl, h1⟩ := hp
    have h1 := below (leaf a ha) (C.digest_lt h1)
    have := sub_one_ok hi
    omega
  | EmptyTree =>
    simp at hp; scalar_tac

end MarginCore
