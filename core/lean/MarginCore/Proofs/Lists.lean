/-
# Proofs: the core's list functions

What `core/src/list.rs` computes, for results: if a function returns, what the result
says. The functions given to `all`, `any`, … come from the host, so they may fail.
-/
module

public import MarginCore.Reading
public meta import Lean.Elab.Tactic

@[expose] public section

namespace MarginCore

open Aeneas Aeneas.Std Result ControlFlow
open margin_core MarginModel

/-- A sequence of two steps returns `r` if the first returns some `y`, and the second,
given `y`, returns `r`. -/
theorem bind_eq_ok {α β : Type} {x : Result α} {f : α → Result β} {r : β} :
    (Std.bind x f) = ok r ↔ ∃ y, x = ok y ∧ f y = ok r := by
  cases x <;> simp

@[simp] theorem ok_eq_ok {α : Type} {x y : α} : (ok x : Result α) = ok y ↔ x = y := by simp

/-- Rust's `x && y`. -/
theorem and_ok {x y : Result Bool} :
    (do let b ← x; if b then y else ok false) = ok true ↔ x = ok true ∧ y = ok true := by
  rw [bind_eq_ok]
  constructor
  · rintro ⟨b, hb, h⟩; cases b <;> simp at h; exact ⟨hb, h⟩
  · rintro ⟨hx, hy⟩; exact ⟨true, hx, by simpa using hy⟩

/-- Rust's `x || y`. -/
theorem or_ok {x y : Result Bool} :
    (do let b ← x; if b then ok true else y) = ok true ↔ x = ok true ∨ (x = ok false ∧ y = ok true) := by
  rw [bind_eq_ok]
  constructor
  · rintro ⟨b, hb, h⟩; cases b <;> simp at h <;> simp_all
  · rintro (hx | ⟨hx, hy⟩)
    · exact ⟨true, hx, by simp⟩
    · exact ⟨false, hx, by simpa using hy⟩

theorem ite_ok {c : Prop} [Decidable c] {y : Result Bool} :
    (if c then y else ok false) = ok true ↔ c ∧ y = ok true := by split <;> simp_all

/-- One step of a loop. -/
theorem loop_step {α β : Type} {body : α → Result (ControlFlow α β)} {x : α} {r : β} :
    loop body x = ok r ↔ body x = ok (.done r) ∨ ∃ y, body x = ok (.cont y) ∧ loop body y = ok r := by
  rw [loop, bind_eq_ok]
  constructor
  · rintro ⟨c, hc, h⟩
    cases c with
    | cont y => exact .inr ⟨y, hc, h⟩
    | done y => simp at h; exact .inl (h ▸ hc)
  · rintro (h | ⟨y, h, h'⟩)
    · exact ⟨_, h, rfl⟩
    · exact ⟨_, h, h'⟩

theorem spec_ok_exists {α : Type} {m : Result α} {p : α → Prop} (h : WP.spec m p) :
    ∃ r, m = ok r ∧ p r := by
  cases m <;> simp_all

/-- `i + 1`, for an index below a bound: it returns the next index. -/
theorem succ_ok {i n : Usize} (h : i.val < n.val) :
    ∃ j, (i + 1#usize : Result Usize) = ok j ∧ j.val = i.val + 1 :=
  spec_ok_exists (UScalar.add_spec (by scalar_tac))

theorem bind_congr {α β : Type} {x : Result α} {f g : α → Result β} (h : ∀ y, f y = g y) :
    Std.bind x f = Std.bind x g := congrArg _ (funext h)

theorem usize_ext {i j : Usize} (h : i.val = j.val) : i = j := by scalar_tac

theorem index_ok {α : Type} {s : Slice α} {i : Usize} {x : α} :
    Slice.index_usize s i = ok x ↔ s.val[i.val]? = some x := by
  simp only [Slice.index_usize, Slice.getElem?_Usize_eq]
  cases s.val[i.val]? <;> simp

theorem vec_index_ok {α : Type} {s : alloc.vec.Vec α} {i : Usize} {x : α} :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) s i = ok x ↔
      s.val[i.val]? = some x := by
  show Slice.index_usize s.slice i = ok x ↔ _
  rw [index_ok]; rfl

theorem to_ok {α : Type} {s t : Slice α} {i : Usize} :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice α) s
      { «end» := i } = ok t ↔ i.val ≤ s.val.length ∧ t.val = s.val.take i.val := by
  simp only [Slice.index_SliceIndexRangeToUsizeSliceInst,
    core.slice.index.SliceIndexRangeToUsizeSlice.index]
  split
  · next h =>
    simp only [ok_eq_ok]
    constructor
    · rintro rfl; exact ⟨by scalar_tac, by simp [List.slice]⟩
    · rintro ⟨-, h⟩; exact Slice.ext _ _ (by simp [List.slice, h])
  · next h => simp; intro h'; exact absurd (by scalar_tac) h

theorem from_ok {α : Type} {s t : Slice α} {i : Usize} :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice α) s
      { start := i } = ok t ↔ i.val ≤ s.val.length ∧ t.val = s.val.drop i.val := by
  simp only [Slice.index_SliceIndexRangeFromUsizeSliceInst,
    core.slice.index.SliceIndexRangeFromUsizeSlice.index]
  split
  · next h =>
    simp only [ok_eq_ok]
    constructor
    · rintro rfl; exact ⟨by scalar_tac, by simp⟩
    · rintro ⟨-, h⟩; exact Slice.ext _ _ (by simp [h])
  · next h => simp; intro h'; exact absurd (by scalar_tac) h

theorem vec_to_ok {α : Type} {s : alloc.vec.Vec α} {t : Slice α} {i : Usize} :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice α) s { «end» := i } = ok t ↔
      i.val ≤ s.val.length ∧ t.val = s.val.take i.val := to_ok (s := s.slice)

theorem vec_from_ok {α : Type} {s : alloc.vec.Vec α} {t : Slice α} {i : Usize} :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice α) s { start := i } = ok t ↔
      i.val ≤ s.val.length ∧ t.val = s.val.drop i.val := from_ok (s := s.slice)

/-! ## The loops -/

section Loops

variable {g : Usize → Result Bool} {n : Usize} {body : Usize → Result (ControlFlow Usize Bool)}

/-- A loop that checks `g i = b` for each `i` below `n`, and stops at the first other. -/
theorem search_loop {b : Bool}
    (hb : ∀ i, body i = if i < n then (do
      let r ← g i
      if r = b then do let j ← (i + 1#usize : Result Usize); ok (ControlFlow.cont j) else ok (ControlFlow.done !b))
      else ok (ControlFlow.done b)) (i : Usize) :
    (loop body i = ok b ↔ ∀ j : Usize, i.val ≤ j.val → j.val < n.val → g j = ok b) ∧
    (loop body i = ok (!b) → ∃ j : Usize, i.val ≤ j.val ∧ j.val < n.val ∧ g j = ok (!b)) := by
  induction hk : n.val - i.val using Nat.strong_induction_on generalizing i with
  | _ k ih =>
  by_cases hi : i < n
  · have hin : i.val < n.val := by scalar_tac
    obtain ⟨j, hj, hjv⟩ := succ_ok hin
    have ih := ih _ (by omega) j rfl
    have step : ∀ r, loop body i = ok r ↔ (g i = ok (!b) ∧ r = !b) ∨ (g i = ok b ∧ loop body j = ok r) := by
      intro r
      rw [loop_step, hb i]
      rw [ite_eq_left hi]
      simp only [bind_eq_ok]
      constructor
      · rintro (⟨c, hc, h⟩ | ⟨y, ⟨c, hc, h⟩, h'⟩)
        · split at h
          · simp [bind_eq_ok] at h
          · next hcb =>
            simp at h
            exact .inl ⟨by rw [hc]; revert hcb; clear * -; cases b <;> cases c <;> simp, by simp [h]⟩
        · split at h
          · next hcb =>
            simp only [hj, Std.bind_ok, ok_eq_ok, ControlFlow.cont.injEq] at h
            exact .inr ⟨hcb ▸ hc, h ▸ h'⟩
          · simp at h
      · rintro (⟨hg, rfl⟩ | ⟨hg, h⟩)
        · exact .inl ⟨_, hg, by cases b <;> simp⟩
        · exact .inr ⟨j, ⟨_, hg, by simp [hj]⟩, h⟩
    constructor
    · rw [step]
      constructor
      · rintro (⟨-, h⟩ | ⟨hg, h⟩)
        · cases b <;> simp at h
        · intro j' h1 h2
          rcases Nat.eq_or_lt_of_le h1 with h3 | h3
          · rwa [← usize_ext h3]
          · exact ih.1.1 h j' (by omega) h2
      · intro h
        exact .inr ⟨h i le_rfl hin, ih.1.2 fun j' h1 h2 ↦ h j' (by omega) h2⟩
    · rw [step]
      rintro (⟨hg, -⟩ | ⟨-, h⟩)
      · exact ⟨i, le_rfl, hin, hg⟩
      · obtain ⟨j', h1, h2, h3⟩ := ih.2 h
        exact ⟨j', by omega, h2, h3⟩
  · have hin : n.val ≤ i.val := by scalar_tac
    have : loop body i = ok b := loop_step.2 (.inl (by rw [hb]; simp [hi]))
    refine ⟨by simp only [this, true_iff]; intro j h1 h2; omega, fun h ↦ ?_⟩
    rw [this] at h; cases b <;> simp at h

end Loops

variable {F α : Type} {f : F}

theorem all_below_ok {I : core.ops.function.Fn F Usize Bool} {n : Usize} :
    list.all_below I n f = ok true ↔ ∀ i : Usize, i.val < n.val → I.call f i = ok true := by
  have := (search_loop (g := I.call f) (n := n) (b := true)
    (body := list.all_below_loop.body I n f) (fun i ↦ by simp [list.all_below_loop.body]) 0#usize).1
  simpa [list.all_below, list.all_below_loop] using this

theorem forall_index {l : Slice α} {P : α → Prop} :
    (∀ i : Usize, i.val < l.val.length → ∃ x, l.val[i.val]? = some x ∧ P x) ↔ ∀ x ∈ l.val, P x := by
  constructor
  · intro h x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have : i ≤ Usize.max := by have := l.property; scalar_tac
    obtain ⟨y, hy, hp⟩ := h (Usize.ofNatCore i (by scalar_tac)) (by simpa using hi)
    simp at hy
    simp_all
  · intro h i hi
    exact ⟨_, List.getElem?_eq_getElem hi, h _ (List.getElem_mem hi)⟩

theorem all_ok {I : core.ops.function.Fn F α Bool} {l : Slice α} :
    list.all I l f = ok true ↔ ∀ x ∈ l.val, I.call f x = ok true := by
  have := (search_loop (g := fun i ↦ do let t ← Slice.index_usize l i; I.call f t) (n := l.len) (b := true)
    (body := list.all_loop.body I l f)
    (fun i ↦ by simp [list.all_loop.body]) 0#usize).1
  rw [← forall_index]
  simp only [bind_eq_ok, index_ok] at this
  simpa [list.all, list.all_loop] using this

theorem any_true {I : core.ops.function.Fn F α Bool} {l : Slice α} (h : list.any I l f = ok true) :
    ∃ x ∈ l.val, I.call f x = ok true := by
  have := (search_loop (g := fun i ↦ do let t ← Slice.index_usize l i; I.call f t) (n := l.len) (b := false)
    (body := list.any_loop.body I l f)
    (fun i ↦ by
      simp only [list.any_loop.body, Std.bind_assoc]
      split
      · exact bind_congr fun t ↦ bind_congr fun r ↦ by cases r <;> simp
      · rfl) 0#usize).2 h
  obtain ⟨i, -, -, h⟩ := this
  obtain ⟨x, hx, h⟩ := bind_eq_ok.1 h
  exact ⟨x, List.mem_of_getElem? (index_ok.1 hx), h⟩

theorem any_false {I : core.ops.function.Fn F α Bool} {l : Slice α} :
    list.any I l f = ok false ↔ ∀ x ∈ l.val, I.call f x = ok false := by
  have := (search_loop (g := fun i ↦ do let t ← Slice.index_usize l i; I.call f t) (n := l.len) (b := false)
    (body := list.any_loop.body I l f)
    (fun i ↦ by
      simp only [list.any_loop.body, Std.bind_assoc]
      split
      · exact bind_congr fun t ↦ bind_congr fun r ↦ by cases r <;> simp
      · rfl) 0#usize).1
  rw [← forall_index]
  simp only [bind_eq_ok, index_ok] at this
  simpa [list.any, list.any_loop] using this

/-- `all_prefix` checks each element with those before it. -/
theorem all_prefix_ok {I : core.ops.function.Fn F (Slice α × α) Bool} {l : Slice α}
    (h : list.all_prefix I l f = ok true) (i : ℕ) (x : α) (hx : l.val[i]? = some x) :
    ∃ s : Slice α, s.val = l.val.take i ∧ I.call f (s, x) = ok true := by
  have := (search_loop (g := fun i ↦ do
      let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice α) l { «end» := i }
      let t ← Slice.index_usize l i
      I.call f (s, t)) (n := l.len) (b := true)
    (body := list.all_prefix_loop.body I l f)
    (fun i ↦ by simp [list.all_prefix_loop.body]) 0#usize).1.1 h
  have hi : i < l.val.length := (List.getElem?_eq_some_iff.1 hx).1
  have hb := l.property
  have h := this (Usize.ofNatCore i (by scalar_tac)) (by simp) (by simpa using hi)
  simp only [bind_eq_ok, to_ok, index_ok] at h
  obtain ⟨s, ⟨-, hs⟩, y, hy, h⟩ := h
  simp at hs hy
  rw [hx] at hy; cases hy
  exact ⟨s, hs, h⟩

@[simp] theorem deref_val {v : alloc.vec.Vec α} : v.deref.val = v.val := by
  simp [alloc.vec.Vec.deref, alloc.vec.Vec.val]

theorem push_ok {v w : alloc.vec.Vec α} {x : α} (h : v.push x = ok w) : w.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h <;> simp at h
  subst h; simp

theorem map_loop_ok {U : Type} {I : core.ops.function.Fn F (Usize × α) U} {l : Slice α}
    {v : alloc.vec.Vec U} (out : alloc.vec.Vec U) (i : Usize) (ho : out.val.length = i.val)
    (hi : i.val ≤ l.val.length) :
    list.map_loop I l f out i = ok v ↔ v.val.length = l.val.length ∧ v.val.take i.val = out.val ∧
      ∀ j : Usize, i.val ≤ j.val → ∀ x, l.val[j.val]? = some x →
        ∃ y, v.val[j.val]? = some y ∧ I.call f (j, x) = ok y := by
  induction hk : l.val.length - i.val using Nat.strong_induction_on generalizing i out with
  | _ k ih =>
  unfold list.map_loop
  rw [loop_step]
  simp only [list.map_loop.body]
  by_cases hin : i < l.len
  · have hin' : i.val < l.val.length := by scalar_tac
    obtain ⟨j, hj, hjv⟩ := succ_ok (n := l.len) (by simpa using hin')
    simp only [hin, ↓reduceIte, bind_eq_ok, index_ok, hj, Std.bind_ok, ok_eq_ok, reduceCtorEq,
      and_false, exists_false, false_or, ControlFlow.cont.injEq]
    have hx := List.getElem?_eq_getElem hin'
    constructor
    · rintro ⟨_, ⟨x, hx', y, hy, out', ho', rfl⟩, h⟩
      have hpush := push_ok ho'
      obtain ⟨h1, h2, h3⟩ := (ih _ (by omega) out' j (by simp [hpush, ho, hjv]) (by omega) rfl).1 h
      rw [hjv, hpush] at h2
      have hv : v.val[i.val]? = some y := by
        rw [← List.getElem?_take_of_lt (Nat.lt_succ_self _), h2, ← ho]; simp
      refine ⟨h1, ?_, fun j' hj' x' hx'' ↦ ?_⟩
      · have := congrArg (List.take i.val) h2
        rwa [List.take_take, Nat.min_eq_left (Nat.le_succ _), List.take_left' ho] at this
      · rcases Nat.eq_or_lt_of_le hj' with he | hl
        · obtain rfl := usize_ext he
          rw [hx'] at hx''; cases hx''
          exact ⟨y, hv, hy⟩
        · exact h3 j' (by omega) x' hx''
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨y, hy, hc⟩ := h3 i le_rfl _ hx
      obtain ⟨out', ho', hov⟩ := spec_ok_exists (alloc.vec.Vec.push_spec out y (by
        have := l.property; omega))
      refine ⟨_, ⟨_, hx, y, hc, out', ho', rfl⟩, ?_⟩
      refine (ih _ (by omega) out' j (by simp [hov, ho, hjv]) (by omega) rfl).2
        ⟨h1, ?_, fun j' hj' ↦ h3 j' (by omega)⟩
      rw [hjv, hov, ← h2, List.take_add_one, hy]; rfl
  · have hin' : i.val = l.val.length := by
      have : l.val.length ≤ i.val := by scalar_tac
      omega
    simp only [hin, ↓reduceIte, ok_eq_ok, ControlFlow.done.injEq, reduceCtorEq, false_and,
      exists_false, or_false]
    constructor
    · rintro rfl
      refine ⟨by omega, by rw [← ho]; simp, fun j hj x hx ↦ ?_⟩
      have := (List.getElem?_eq_some_iff.1 hx).1; omega
    · rintro ⟨h1, h2, -⟩
      exact (alloc.vec.Vec.eq_iff _ _).2 (by rw [← h2, hin', ← h1, List.take_length])

/-- `map` applies its function to each index and element. -/
theorem map_ok {U : Type} {I : core.ops.function.Fn F (Usize × α) U} {l : Slice α}
    {v : alloc.vec.Vec U} : list.map I l f = ok v ↔ v.val.length = l.val.length ∧
      ∀ i : Usize, ∀ x, l.val[i.val]? = some x → ∃ y, v.val[i.val]? = some y ∧ I.call f (i, x) = ok y := by
  unfold list.map
  rw [map_loop_ok _ _ (by simp) (by simp)]
  simp

/-- Read a hypothesis `f x = ok r` step by step: each call, what it returned; each test,
its outcome. -/
macro "steps" "at" h:ident : tactic => `(tactic| simp only [bind_eq_ok, Bool.exists_bool,
  Bool.false_eq_true, ↓reduceIte, ite_ok, ok_eq_ok, and_false, false_and, false_or, or_false,
  and_true, true_and, vec_index_ok, index_ok, to_ok, from_ok, vec_to_ok, vec_from_ok, deref_val] at $h:ident)

open Lean Elab Tactic Meta in
/-- In a hypothesis `f x = r`, unfold `f`; if it is a call of a closure, unfold the
closure's body. Then read it step by step (`steps`). -/
elab "call" "at" h:ident : tactic => withMainContext do
  let fvar ← getFVarId h
  let ty ← instantiateMVars (← fvar.getType)
  let some (α, lhs, rhs) := ty.eq? | throwError "not an equation"
  let lhs ← whnfR lhs
  let some lhs ← unfoldDefinition? lhs | throwError "cannot unfold {lhs}"
  let ty' ← mkEq lhs.headBeta rhs
  let _ := α
  let g ← (← getMainGoal).replaceLocalDeclDefEq fvar ty'
  replaceMainGoal [g]
  evalTactic (← `(tactic| (try dsimp only [Aeneas.Std.uncurry] at $h:ident); (try steps at $h)))

/-! ## Lists of names and kernels -/

variable {N E T S D K M : Type} [Formats.DeclForm N E T] {H : host.Host S N T D K M}
  {W : Ideal N E T D K M}

theorem mem_ok (C : Correct H W) {n : N} {l : Slice N} {r : Bool} (h : list.mem H n l = ok r) :
    r = true ↔ n ∈ l.val := by
  cases r with
  | true =>
    obtain ⟨x, hx, h⟩ := any_true h
    have h : H.name_eq n x = ok true := h
    simp [(C.name_eq h).1 rfl, hx]
  | false =>
    simp only [Bool.false_eq_true, false_iff]
    intro hn
    have h : H.name_eq n n = ok false := any_false.1 h n hn
    exact absurd ((C.name_eq h).2 rfl) (by simp)

theorem subset_ok (C : Correct H W) {a b : Slice N} (h : list.subset H a b = ok true) :
    ∀ n ∈ a.val, n ∈ b.val :=
  fun n hn ↦ (mem_ok C (show list.mem H n b = ok true from all_ok.1 h n hn)).1 rfl

theorem same_ok (C : Correct H W) {a b : Slice N} (h : list.same H a b = ok true) : a.val = b.val := by
  unfold list.same at h
  simp only at h
  split at h
  · next hl =>
    have hl : a.val.length = b.val.length := by scalar_tac
    refine List.ext_getElem hl fun i hi hi' ↦ ?_
    have hb := a.property
    have h := all_below_ok.1 h (Usize.ofNatCore i (by scalar_tac)) (by simpa using hi)
    have h : (do
      let t ← Slice.index_usize a _
      let t1 ← Slice.index_usize b _
      H.name_eq t t1) = ok true := h
    simp only [bind_eq_ok, index_ok] at h
    obtain ⟨x, hx, y, hy, h⟩ := h
    simp at hx hy
    obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.1 hx
    obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.1 hy
    exact (C.name_eq h).1 rfl
  · simp at h

theorem has_kernel_ok (C : Correct H W) {k : K} {l : Slice K} (h : list.has_kernel H k l = ok true) :
    k ∈ l.val := by
  obtain ⟨x, hx, h⟩ := any_true h
  have h : H.kernel_eq k x = ok true := h
  exact (C.kernel_eq h).1 rfl ▸ hx

/-! ## Lookups -/

/-- **What `guest::find` finds defines the name.** Nothing is assumed of the index, of the
order of names, or of `search`. -/
theorem find_ok (C : Correct H W) {inp : data.Input N T D K M} {n : N} {i k : Usize}
    (h : guest.find H inp n = ok (some (i, k))) :
    ∃ z, inp.items.val[i.val]? = some z ∧ z.names.val[k.val]? = some n := by
  unfold guest.find at h
  obtain ⟨p, -, h⟩ := bind_eq_ok.1 h
  dsimp only at h
  split at h
  · obtain ⟨⟨i', k'⟩, -, h⟩ := bind_eq_ok.1 h
    obtain ⟨z, hz, h⟩ := bind_eq_ok.1 h
    obtain ⟨m, hm, h⟩ := bind_eq_ok.1 h
    obtain ⟨b, hb, h⟩ := bind_eq_ok.1 h
    cases b with
    | false => simp at h
    | true =>
      simp only [↓reduceIte, ok_eq_ok, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨z, vec_index_ok.1 hz, (C.name_eq hb).1 rfl ▸ vec_index_ok.1 hm⟩
  · simp at h

/-- A check of the place that `guest::find` gives: it gives one, and the check passes. -/
theorem found_ok (C : Correct H W) {inp : data.Input N T D K M} {n : N}
    {f : Usize × Usize → Result Bool}
    (h : (do let o ← guest.find H inp n; match o with | none => ok false | some p => f p) = ok true) :
    ∃ i k z, inp.items.val[i.val]? = some z ∧ n ∈ z.names.val ∧ f (i, k) = ok true := by
  obtain ⟨o, ho, h⟩ := bind_eq_ok.1 h
  rcases o with _ | ⟨i, k⟩
  · simp at h
  · obtain ⟨z, hz, hn⟩ := find_ok C ho
    exact ⟨i, k, z, hz, List.mem_of_getElem? hn, h⟩

/-- `guest::defined`: an item of the range defines the name. -/
theorem defined_ok (C : Correct H W) {inp : data.Input N T D K M} {n : N} {a b : Usize}
    (h : guest.defined H inp n a b = ok true) :
    ∃ i z, a.val ≤ i ∧ i < b.val ∧ inp.items.val[i]? = some z ∧ n ∈ z.names.val := by
  obtain ⟨i, _, z, hz, hn, h⟩ := found_ok C h
  have h : (if a ≤ i then ok (decide (i < b)) else ok false) = ok true := h
  split at h
  · next ha => exact ⟨i.val, z, by scalar_tac, by simpa using h, hz, hn⟩
  · simp at h

end MarginCore
