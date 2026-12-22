/-
# Proofs: the core accepts only valid tables

`expr_ok` (`core/src/table.rs`) reads a table node by node. `Read T s` says what its state
`s` holds once the nodes `T` are read.
-/
module

public import MarginCore.Proofs.Syntax
public import Mathlib.Data.List.Fold
public import Mathlib.Data.List.Lex

@[expose] public section

namespace MarginCore

open Aeneas Aeneas.Std Result ControlFlow
open MarginModel MarginModel.Formats
open margin_core

/-! ## Order -/

/-- `a` comes before `b`: byte by byte, a proper prefix first. -/
def Before (a b : Bytes) : Prop := a.map UInt8.toNat < b.map UInt8.toNat

theorem byte_toNat (x : Std.U8) : (byte x).toNat = x.val := by
  simp only [byte, UInt8.toNat_ofNat']
  exact Nat.mod_eq_of_lt (by scalar_tac)

theorem cons_before {x y : UInt8} {a b : Bytes} :
    Before (x :: a) (y :: b) ↔ x.toNat < y.toNat ∨ x.toNat = y.toNat ∧ Before a b := by
  simp only [Before, List.map_cons]
  exact List.cons_lt_cons_iff

/-- `bytes_lt` is the order of byte strings. -/
theorem bytes_lt_ok {a b : Slice Std.U8} (h : ce.bytes_lt a b = ok true) :
    Before (toBytes a.val) (toBytes b.val) := by
  have key : ∀ (k : ℕ) (i : Usize), a.val.length - i.val = k → i.val ≤ a.val.length →
      i.val ≤ b.val.length → loop (ce.bytes_lt_loop.body a b) i = ok true →
      Before (toBytes (a.val.drop i.val)) (toBytes (b.val.drop i.val)) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
    intro i hk hia hib h
    rw [loop_step] at h
    by_cases ha : i.val < a.val.length <;> by_cases hb : i.val < b.val.length
    · have h1 : i < Slice.len a := by scalar_tac
      have h2 : i < Slice.len b := by scalar_tac
      obtain ⟨j, hj, hjv⟩ := succ_ok (i := i) (n := Slice.len a) (by scalar_tac)
      rw [List.drop_eq_getElem_cons ha, List.drop_eq_getElem_cons hb]
      simp only [toBytes, List.map_cons]
      rw [cons_before, byte_toNat, byte_toNat]
      simp only [ce.bytes_lt_loop.body, h1, h2, ↓reduceIte, bind_eq_ok, index_ok,
        List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb, Option.some.injEq,
        exists_eq_left'] at h
      rcases h with h | ⟨y, h, h'⟩ <;> split at h
      · exact .inl (by scalar_tac)
      · split at h <;> simp [bind_eq_ok] at h
      · simp at h
      · split at h
        · simp at h
        · simp only [hj, Std.bind_ok, ok_eq_ok, ControlFlow.cont.injEq] at h
          subst h
          refine .inr ⟨by scalar_tac, ?_⟩
          have := ih _ (by omega) j rfl (by omega) (by omega) h'
          rwa [hjv] at this
    · have h1 : i < Slice.len a := by scalar_tac
      have h2 : ¬ i < Slice.len b := by scalar_tac
      have h3 : ¬ b.val.length > a.val.length := by omega
      simp [ce.bytes_lt_loop.body, h1, h2] at h
      omega
    · rw [List.drop_eq_nil_of_le (by omega), List.drop_eq_getElem_cons hb]
      exact List.nil_lt_cons _ _
    · have h1 : ¬ i < Slice.len a := by scalar_tac
      simp [ce.bytes_lt_loop.body, h1] at h
      omega
  simpa using key _ 0#usize rfl (by simp) (by simp) h

theorem before_lt : ∀ {a b : Bytes}, Before a b → BytesLt a b
  | [], [], h => absurd h (List.lt_irrefl _)
  | [], _ :: _, _ => .nil
  | _ :: _, [], h => absurd h (List.not_lt_nil _)
  | x :: a, y :: b, h => by
    rcases cons_before.1 h with h | ⟨h, h'⟩
    · exact .rel (UInt8.lt_iff_toNat_lt.2 h)
    · obtain rfl := UInt8.toNat_inj.1 h
      exact .cons (before_lt h')

/-! ## One node -/

/-- What a loop over the indices of a slice says of its elements. -/
theorem index_all {α : Type} {l : Slice α} {f : α → Result Bool}
    (h : ∀ j : Usize, (0#usize : Usize).val ≤ j.val → j.val < (Slice.len l).val →
      (do let x ← Slice.index_usize l j; f x) = ok true) : ∀ x ∈ l.val, f x = ok true := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have h1 := h (Usize.ofNatCore i (by have := l.property; scalar_tac)) (by simp) (by simpa using hi)
  simp only [bind_eq_ok, index_ok] at h1
  obtain ⟨y, hy, h1⟩ := h1
  simp [List.getElem?_eq_getElem hi] at hy
  exact hy ▸ h1

theorem u32_usize (x : Std.U32) : (UScalar.cast .Usize x).val = x.val :=
  UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by
    have := x.hBounds
    rcases System.Platform.numBits_eq with hp | hp <;>
      simp only [UScalarTy.numBits, hp] at this ⊢ <;> omega)

theorem children_ok {n : ce.Node} {c : alloc.vec.Vec Std.U32} (h : table.children n = ok c) :
    c.val.map (·.val) = (nodeOf n).children := by
  unfold table.children at h
  cases n with
  | App a b | Lam a b | Forall a b =>
    run at h; obtain ⟨o, h1, h2⟩ := h
    rw [push_ok h2, push_ok h1]; simp [nodeOf, Draft.Node.children]
  | Let a b c nd =>
    run at h; obtain ⟨o, h1, o', h2, h3⟩ := h
    rw [push_ok h3, push_ok h2, push_ok h1]; simp [nodeOf, Draft.Node.children]
  | Proj s i a => rw [push_ok h]; simp [nodeOf, Draft.Node.children]
  | _ => run at h; subst h; simp [nodeOf, Draft.Node.children]

theorem earlier_ok {c : Slice Std.U32} {n : Usize} (h : table.earlier c n = ok true) :
    ∀ x ∈ c.val, x.val < n.val := by
  have key := (search_loop (n := Slice.len c) (b := true)
    (g := fun i ↦ do let x ← Slice.index_usize c i; ok (decide (UScalar.cast .Usize x < n)))
    (body := table.earlier_loop.body c n) (fun i ↦ by
      simp only [table.earlier_loop.body, Std.bind_assoc, lift, Std.bind_ok]
      split
      · refine bind_congr fun x ↦ ?_
        by_cases hx : UScalar.cast .Usize x < n
        · have : ¬ UScalar.cast .Usize x ≥ n := by scalar_tac
          simp [hx, this]
        · have : UScalar.cast .Usize x ≥ n := by scalar_tac
          simp [hx, this]
      · rfl) 0#usize).1.1 h
  intro x hx
  have := index_all key x hx
  simp only [ok_eq_ok, decide_eq_true_eq] at this
  rw [← u32_usize]; exact this

theorem height_ok {c hs : Slice Std.U32} {r : Std.U32} (h : table.height c hs = ok r) :
    r.val = (c.val.map fun x ↦ (hs.val.map (·.val)).getD x.val 0 + 1).foldr max 0 := by
  have := each_loop (l := c)
    (P := fun l o r ↦ r.val = (l.map fun x ↦ (hs.val.map (·.val)).getD x.val 0 + 1).foldl max o.val)
    (f := fun (x : Std.U32) (o : Std.U32) ↦ do
      let y ← Slice.index_usize hs (UScalar.cast .Usize x)
      if y ≥ o then y + 1#u32 else ok o)
    (by simp) (fun {x l o o' r} h h' ↦ by
      rw [h', List.map_cons, List.foldl_cons]
      congr 1
      simp only [bind_eq_ok, index_ok, u32_usize] at h
      obtain ⟨y, hy, h⟩ := h
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, hy]
      simp only [Option.map_some, Option.getD_some]
      split at h
      · have := UScalar.add_equiv y 1#u32
        rw [h, Result.match.ok] at this
        have := this.2.1
        scalar_tac
      · rw [ok_eq_ok] at h; subst h; scalar_tac)
    (fun o i ↦ by simp only [table.height_loop.body, Std.bind_assoc, lift, Std.bind_ok]) h
  rw [this, List.foldl_eq_foldr]; rfl

theorem index_mut_ok {α : Type} {v : alloc.vec.Vec α} {i : Usize} {p : α × (α → alloc.vec.Vec α)}
    (h : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i = ok p) (x : α) :
    (p.2 x).val = v.val.set i.val x := by
  rw [alloc.vec.Vec.index_mut_slice_index, alloc.vec.Vec.index_mut_usize] at h
  obtain ⟨y, -, h⟩ := bind_eq_ok.1 h
  obtain rfl := ok_eq_ok.1 h
  exact alloc.vec.Vec.set_val_eq v i x

theorem mark_ok {c : Slice Std.U32} {u r : alloc.vec.Vec Bool} (h : table.mark c u = ok r) :
    r.val.length = u.val.length ∧
      ∀ i, r.val[i]? = some true → u.val[i]? = some true ∨ i ∈ c.val.map (·.val) := by
  exact each_loop (l := c)
    (P := fun l u r ↦ r.val.length = u.val.length ∧
      ∀ i, r.val[i]? = some true → u.val[i]? = some true ∨ i ∈ l.map (·.val))
    (f := fun (x : Std.U32) (o : alloc.vec.Vec Bool) ↦ do
      let p ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool) o
        (UScalar.cast .Usize x)
      ok (p.2 true))
    (fun o ↦ ⟨rfl, fun _ h ↦ .inl h⟩) (fun {x l o o' r} h h' ↦ by
      run at h
      obtain ⟨p, hp, rfl⟩ := h
      have hp := index_mut_ok hp true
      rw [u32_usize] at hp
      refine ⟨by rw [h'.1, hp, List.length_set], fun i hi ↦ ?_⟩
      rw [List.map_cons, List.mem_cons]
      rcases h'.2 i hi with h | h
      · by_cases hx : x.val = i
        · exact .inr (.inl hx.symm)
        · rw [hp, List.getElem?_set_ne hx] at h; exact .inl h
      · exact .inr (.inr h))
    (fun o i ↦ by
      simp only [table.mark_loop.body, Std.bind_assoc, lift, Std.bind_ok]; rfl) h

theorem all_used_ok {u : Slice Bool} (h : table.all_used u = ok true) :
    ∀ i, i + 1 < u.val.length → u.val[i]? = some true := by
  have key := (search_loop (n := Slice.len u) (b := true)
    (g := fun i ↦ do let j ← (i - 1#usize : Result Usize); Slice.index_usize u j)
    (body := table.all_used_loop.body u) (fun i ↦ by
      simp only [table.all_used_loop.body, Std.bind_assoc]
      split
      · exact bind_congr fun x ↦ bind_congr fun b ↦ by cases b <;> simp
      · rfl) 1#usize).1.1 h
  intro i hi
  have hu := u.property
  obtain ⟨k, hk⟩ : ∃ k : Usize, k.val = i + 1 := ⟨Usize.ofNatCore (i + 1) (by scalar_tac), by simp⟩
  have h1 := key k (by simp [hk]) (by simpa [hk] using hi)
  simp only [bind_eq_ok, index_ok] at h1
  obtain ⟨j, hj, h1⟩ := h1
  have := of_spec (UScalar.sub_spec (x := k) (y := 1#usize) (by simp [hk])) hj
  simp only [hk, UScalar.ofNatCore_val_eq] at this
  rwa [show j.val = i by omega] at h1

/-! ## The nodes read so far -/

abbrev Table := Draft.Table ce.Name ce.Level ce.Literal

/-- State `s` is that of the check after the nodes `T`. -/
structure Read (T : Table) (s : table.Seen) : Prop where
  closed : T.Closed
  heights : s.heights.val.map (·.val) = (Draft.scan Draft.Node.height 0 T).toList
  sorted : T.keys.IsChain Draft.KeyLt
  last : ∀ k ∈ T.keys.getLast?, k.2 = toBytes s.last.val
  length : s.used.val.length = T.length
  used : ∀ i, s.used.val[i]? = some true → i ∈ T.flatMap Draft.Node.children

theorem keys_snoc (T : Table) (n : Draft.Node ce.Name ce.Level ce.Literal ℕ) :
    (T ++ [n]).keys = T.keys ++
      [((n.map ((Draft.scan Draft.Node.height 0 T).getD · 0)).height, enc n)] := by
  unfold Draft.Table.keys
  rw [Draft.scan_snoc, Array.toList_push, List.map_append, List.zip_append (by simp [Draft.scan_size])]
  rfl

theorem read_ok {T : Table} {s s' : table.Seen} {n : ce.Node} (hT : Read T s)
    (h : table.read n s = ok (true, s')) : Read (T ++ [nodeOf n]) s' := by
  unfold table.read at h
  simp only [bind_eq_ok] at h
  obtain ⟨c, hc, b, hb, h⟩ := h
  cases b
  · simp at h
  simp only [↓reduceIte, bind_eq_ok] at h
  obtain ⟨k, hk, y, hy, b, hf, h⟩ := h
  cases b
  · simp at h
  simp only [↓reduceIte, bind_eq_ok, ok_eq_ok, Prod.mk.injEq, true_and] at h
  obtain ⟨u, hu, hs', hhs, us, hus, rfl⟩ := h
  have hc := children_ok hc
  have len : s.heights.val.length = T.length := by
    simpa [Draft.scan_size] using congrArg List.length hT.heights
  have early : ∀ i ∈ (nodeOf n).children, i < T.length := by
    intro i hi
    rw [← hc] at hi
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hi
    have := earlier_ok hb x (by simpa using hx)
    simpa [len] using this
  have hk : k.val = ((nodeOf n).map ((Draft.scan Draft.Node.height 0 T).getD · 0)).height := by
    rw [height_ok hk, Draft.Node.height, Draft.Node.children_map, ← hc, deref_val, deref_val,
      hT.heights, List.map_map, List.map_map]
    refine congrArg (List.foldr max 0) (List.map_congr_left fun x _ ↦ ?_)
    simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]
  have hy : toBytes y.val = enc (nodeOf n) := by
    have := node_adds hy
    simp only [Adds, new_val, toBytes_nil, List.nil_append] at this
    exact this
  obtain ⟨hul, hum⟩ := mark_ok hu
  rw [deref_val, hc] at hum
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi j hj
    simp only [List.length_append, List.length_singleton] at hi
    by_cases hl : i < T.length
    · rw [List.getElem_append_left hl] at hj; exact hT.closed i hl j hj
    · obtain rfl : i = T.length := by omega
      simp only [List.getElem_concat_length] at hj
      exact early j hj
  · rw [push_ok hhs, Draft.scan_snoc, Array.toList_push, List.map_append, hT.heights, ← hk]; rfl
  · rw [keys_snoc, ← hk, ← hy]
    refine List.isChain_append.2 ⟨hT.sorted, List.isChain_singleton _, ?_⟩
    rintro a ha b hb
    simp only [List.head?_cons, Option.mem_some_iff] at hb
    subst hb
    have ha2 := hT.last a ha
    have ha1 : (s.heights.val.map (·.val)).getLast? = some a.1 := by
      have hz : T.keys.map Prod.fst = (Draft.scan Draft.Node.height 0 T).toList := by
        rw [Draft.Table.keys, List.map_fst_zip]; simp [Draft.scan_size]
      rw [hT.heights, ← hz, List.getLast?_map, show T.keys.getLast? = some a from ha]; rfl
    rw [List.getLast?_eq_getElem?, List.length_map, List.getElem?_map] at ha1
    unfold table.follows at hf
    by_cases h0 : alloc.vec.Vec.len s.heights = 0#usize
    · have : s.heights.val = [] := List.eq_nil_of_length_eq_zero (by simpa using congrArg UScalar.val h0)
      simp [this] at ha1
    simp only [h0, ↓reduceIte, bind_eq_ok, vec_index_ok] at hf
    obtain ⟨i, hi, l, hl, hf⟩ := hf
    have pos : 1 ≤ s.heights.val.length := by
      by_contra hc
      exact h0 (by scalar_tac)
    have hi := of_spec (UScalar.sub_spec (x := alloc.vec.Vec.len s.heights) (y := 1#usize)
      (by simpa using pos)) hi
    have hi : i.val = s.heights.val.length - 1 := by simp at hi; omega
    rw [← hi, hl] at ha1
    simp only [Option.map_some, Option.some.injEq] at ha1
    split at hf
    · exact .inl (by rw [← ha1]; scalar_tac)
    · split at hf
      · next e =>
        refine .inr ⟨by rw [← ha1, e], ?_⟩
        rw [ha2]
        simpa using before_lt (bytes_lt_ok hf)
      · simp at hf
  · rw [keys_snoc]
    intro k hk
    simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.mem_some_iff] at hk
    subst hk; exact hy.symm
  · rw [push_ok hus]; simp [hul, hT.length]
  · intro i hi
    rw [push_ok hus] at hi
    rw [List.flatMap_append, List.mem_append]
    by_cases hl : i < u.val.length
    · rw [List.getElem?_append_left hl] at hi
      rcases hum i hi with h | h
      · exact .inl (hT.used i h)
      · exact .inr (by simpa using h)
    · rw [List.getElem?_append_right (by omega)] at hi
      cases hj : i - u.val.length <;> simp [hj] at hi

/-- **`expr_ok` accepts only valid tables.** -/
theorem expr_ok_ok {e : ce.Expr} (h : table.expr_ok e = ok true) : (table e).Valid := by
  have key : ∀ (k : ℕ) (i : Usize) (s : table.Seen), e.nodes.val.length - i.val = k →
      Read ((e.nodes.val.take i.val).map nodeOf) s →
      loop (fun (s, i) ↦ table.expr_ok_loop.body e s i) (s, i) = ok true → (table e).Valid := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
    intro i s hk hs h
    rw [loop_step] at h
    by_cases hi : i.val < e.nodes.val.length
    · have h1 : i < alloc.vec.Vec.len e.nodes := by scalar_tac
      obtain ⟨j, hj, hjv⟩ := succ_ok (i := i) (n := alloc.vec.Vec.len e.nodes) (by simpa using hi)
      simp only [table.expr_ok_loop.body, h1, ↓reduceIte, bind_eq_ok, vec_index_ok] at h
      rcases h with ⟨n, hn, ⟨b, s'⟩, hr, h⟩ | ⟨⟨s1, j'⟩, ⟨n, hn, ⟨b, s'⟩, hr, h⟩, h'⟩
      · cases b <;> simp [bind_eq_ok] at h
      · cases b
        · simp at h
        obtain ⟨j2, h2, h⟩ := bind_eq_ok.1 h
        rw [hj, ok_eq_ok] at h2
        simp only [ok_eq_ok, ControlFlow.cont.injEq, Prod.mk.injEq] at h
        subst h2
        obtain ⟨rfl, rfl⟩ := h
        refine ih _ (by omega) j s' rfl ?_ h'
        rw [hjv, List.take_add_one, hn, List.map_append]
        exact read_ok hs hr
    · have h1 : ¬ i < alloc.vec.Vec.len e.nodes := by scalar_tac
      simp only [table.expr_ok_loop.body, h1, ↓reduceIte] at h
      rw [List.take_of_length_le (by omega)] at hs
      change Read (table e) s at hs
      by_cases h0 : alloc.vec.Vec.len e.nodes > 0#usize
      · simp only [h0, ↓reduceIte, bind_eq_ok, ok_eq_ok, reduceCtorEq, and_false, exists_false,
          false_and, or_false, ControlFlow.done.injEq, exists_eq_right] at h
        have hu := all_used_ok h
        rw [deref_val, hs.length] at hu
        refine ⟨?_, ?_, hs.sorted, fun i hi ↦ hs.used i (hu i (by omega))⟩
        · intro hn
          have : (table e).length = 0 := by rw [hn]; rfl
          simp only [table, List.length_map] at this
          scalar_tac
        · rintro ⟨n, i⟩ hp c hc
          obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 (List.mk_mem_zipIdx_iff_getElem?.1 hp)
          exact hs.closed i hi c hc
      · simp [h0] at h
  refine key _ 0#usize _ rfl ?_ h
  exact ⟨fun i hi ↦ by simp at hi, by simp [Draft.scan], by simp [Draft.Table.keys],
    by simp [Draft.Table.keys], by simp, by simp⟩

/-! ## Declarations -/

namespace CE

/-- The terms of a declaration. -/
def terms : ce.Decl → List ce.Expr
  | .Axiom c _ | .Stmt _ c => [c.ty]
  | .Defn c v _ _ _ | .Thm c v _ | .Opaque c v _ _ => [c.ty, v]
  | .Quot => []
  | d@(.Induct ..) => body d

end CE

theorem ctors_ok_ok {l : Slice ce.Ctor} (h : table.ctors_ok l = ok true) :
    ∀ c ∈ l.val, (table c.ty).Valid := by
  have key := (search_loop (n := Slice.len l) (b := true)
    (g := fun i ↦ do let c ← Slice.index_usize l i; table.expr_ok c.ty)
    (body := table.ctors_ok_loop.body l) (fun i ↦ by
      simp only [table.ctors_ok_loop.body, Std.bind_assoc]
      split
      · exact bind_congr fun x ↦ bind_congr fun b ↦ by cases b <;> simp
      · rfl) 0#usize).1.1 h
  intro c hc
  exact expr_ok_ok (index_all (f := fun c ↦ table.expr_ok c.ty) key c hc)

theorem types_ok_ok {l : Slice ce.IndType} (h : table.types_ok l = ok true) :
    ∀ t ∈ l.val, (table t.ty).Valid ∧ ∀ c ∈ t.ctors.val, (table c.ty).Valid := by
  have key := (search_loop (n := Slice.len l) (b := true)
    (g := fun i ↦ do
      let t ← Slice.index_usize l i
      let b ← table.expr_ok t.ty
      if b then table.ctors_ok t.ctors.deref else ok false)
    (body := table.types_ok_loop.body l) (fun i ↦ by
      simp only [table.types_ok_loop.body, Std.bind_assoc]
      split
      · refine bind_congr fun x ↦ bind_congr fun b ↦ ?_
        cases b
        · simp
        · simp only [↓reduceIte]; exact bind_congr fun b ↦ by cases b <;> simp
      · rfl) 0#usize).1.1 h
  intro t ht
  have h1 := and_ok.1 (index_all (f := fun (t : ce.IndType) ↦ do
    let b ← table.expr_ok t.ty
    if b then table.ctors_ok t.ctors.deref else ok false) key t ht)
  exact ⟨expr_ok_ok h1.1, fun c hc ↦ ctors_ok_ok h1.2 c (by simpa using hc)⟩

theorem decl_ok_ok {d : ce.Decl} (h : table.decl_ok d = ok true) :
    ∀ e ∈ CE.terms d, (table e).Valid := by
  unfold table.decl_ok at h
  cases d with
  | Axiom c u | Stmt k c => simpa [CE.terms] using expr_ok_ok h
  | Defn _ _ _ _ _ | Thm _ _ _ | Opaque _ _ _ _ =>
    simpa [CE.terms] using ⟨expr_ok_ok (and_ok.1 h).1, expr_ok_ok (and_ok.1 h).2⟩
  | Quot => simp [CE.terms]
  | Induct ls n ts u =>
    have := types_ok_ok h
    rw [deref_val] at this
    intro e he
    simp only [CE.terms, CE.body, List.mem_flatMap, List.mem_cons, List.mem_map] at he
    obtain ⟨t, ht, rfl | ⟨c, hc, rfl⟩⟩ := he
    · exact (this t ht).1
    · exact (this t ht).2 c hc

end MarginCore
