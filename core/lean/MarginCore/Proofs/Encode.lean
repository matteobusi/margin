/-
# Proofs: the encoder writes the formats' bytes

Each function of `core/src/encode.rs` adds the encoding (`enc`) of its value to `out`.
-/
module

public import MarginCore.Real.CE
public import MarginCore.Proofs.Lists

@[expose] public section

namespace MarginCore

open Aeneas Aeneas.Std Result ControlFlow
open MarginModel MarginModel.Formats
open margin_core

/-! ## Vectors and loops -/

/-- What a specification says of a result. -/
theorem of_spec {α : Type} {m : Result α} {p : α → Prop} {r : α} (h : WP.spec m p) (hm : m = ok r) :
    p r := by
  obtain ⟨r', h1, h2⟩ := spec_ok_exists h
  rw [hm, ok_eq_ok] at h1; exact h1 ▸ h2

theorem clone_u8 : ∀ (l : List Std.U8), ∀ r, List.clone core.clone.CloneU8.clone l = ok r → r.val = l := by
  intro l r h
  have := List.clone_spec (clone := core.clone.CloneU8.clone) (l := l) (by intro x _; rfl)
  exact (of_spec this h).1

theorem extend_ok {v r : alloc.vec.Vec Std.U8} {s : Slice Std.U8}
    (h : alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s = ok r) : r.val = v.val ++ s.val := by
  unfold alloc.vec.Vec.extend_from_slice at h
  split at h
  · obtain ⟨s', hs, h⟩ := bind_eq_ok.1 h
    rw [ok_eq_ok] at h
    subst h
    simp [clone_u8 _ _ hs]
  · simp at h

/-- A loop over a list `l`, with a state: if each step on element `x` relates the states by
`R x`, the loop relates them by `P l`, for each `P` that `R` builds. -/
theorem fold_loop {α σ : Type} {l : List α} {R : α → σ → σ → Prop} {P : List α → σ → σ → Prop}
    {body : σ × Usize → Result (ControlFlow (σ × Usize) σ)}
    (nil : ∀ o, P [] o o) (cons : ∀ {x l o o' r}, R x o o' → P l o' r → P (x :: l) o r)
    (done : ∀ {o i r}, body (o, i) = ok (.done r) → l.length ≤ i.val ∧ r = o)
    (cont : ∀ {o i o' j}, body (o, i) = ok (.cont (o', j)) →
      j.val = i.val + 1 ∧ ∃ x, l[i.val]? = some x ∧ R x o o') :
    ∀ {o i r}, loop body (o, i) = ok r → P (l.drop i.val) o r := by
  intro o i r h
  induction hk : l.length - i.val using Nat.strong_induction_on generalizing o i with
  | _ k ih =>
  rcases loop_step.1 h with h | ⟨⟨o', j⟩, h, h'⟩
  · obtain ⟨hl, rfl⟩ := done h
    rw [List.drop_eq_nil_of_le hl]
    exact nil _
  · obtain ⟨hj, x, hx, hR⟩ := cont h
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hx
    rw [List.drop_eq_getElem_cons hi]
    exact cons hR (hj ▸ ih _ (by omega) h' rfl)

/-- The same, for a loop that does `f x` with each element `x`. -/
theorem each_loop {α σ : Type} {l : Slice α} {f : α → σ → Result σ} {P : List α → σ → σ → Prop}
    {body : σ × Usize → Result (ControlFlow (σ × Usize) σ)} (nil : ∀ o, P [] o o)
    (cons : ∀ {x l o o' r}, f x o = ok o' → P l o' r → P (x :: l) o r)
    (hb : ∀ o i, body (o, i) = if i < Slice.len l then (do
      let x ← Slice.index_usize l i
      let o' ← f x o
      let j ← (i + 1#usize : Result Usize)
      ok (ControlFlow.cont (o', j))) else ok (ControlFlow.done o)) {o r : σ}
    (h : loop body (o, 0#usize) = ok r) : P l.val o r := by
  have key := fold_loop (l := l.val) (R := fun x o o' ↦ f x o = ok o') nil cons ?_ ?_ h
  · simpa using key
  · intro o i r hd
    rw [hb] at hd
    split at hd
    · simp [bind_eq_ok] at hd
    · simp only [ok_eq_ok, ControlFlow.done.injEq] at hd
      exact ⟨by scalar_tac, hd.symm⟩
  · intro o i o' j hc
    rw [hb] at hc
    split at hc
    · next hi =>
      simp only [bind_eq_ok, index_ok, ok_eq_ok, ControlFlow.cont.injEq, Prod.mk.injEq] at hc
      obtain ⟨x, hx, o2, ho, j', hj, rfl, rfl⟩ := hc
      obtain ⟨j2, h2, h3⟩ := succ_ok (i := i) (n := Slice.len l) (by scalar_tac)
      rw [hj, ok_eq_ok] at h2
      exact ⟨h2 ▸ h3, x, hx, ho⟩
    · simp at hc

/-! ## What "adds" means -/

/-- `r` is `o` with the bytes `b` added. -/
def Adds (b : Bytes) (o r : alloc.vec.Vec Std.U8) : Prop := toBytes r.val = toBytes o.val ++ b

theorem Adds.trans {a b : Bytes} {o m r : alloc.vec.Vec Std.U8} (h : Adds a o m) (h' : Adds b m r) :
    Adds (a ++ b) o r := by unfold Adds at *; rw [h', h, List.append_assoc]

theorem adds_nil (o : alloc.vec.Vec Std.U8) : Adds [] o o := (List.append_nil _).symm

theorem push_adds {o r : alloc.vec.Vec Std.U8} {x : Std.U8} (h : alloc.vec.Vec.push o x = ok r) :
    Adds [byte x] o r := by
  unfold Adds; rw [push_ok h]; simp [toBytes]

theorem extend_adds {o r : alloc.vec.Vec Std.U8} {s : Slice Std.U8}
    (h : alloc.vec.Vec.extend_from_slice core.clone.CloneU8 o s = ok r) : Adds (toBytes s.val) o r := by
  unfold Adds; rw [extend_ok h]; simp

theorem encAll_u8 (l : List Std.U8) : encAll l = toBytes l := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [encAll, ih]; rfl

theorem cast_u8 {x : Std.U64} (h : x.val < 256) : byte (UScalar.cast .U8 x) = x.val.toUInt8 := by
  have : (UScalar.cast .U8 x).val = x.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq .U8 x (by simpa using h)
  simp only [byte, this]

theorem uvar_adds {n : Std.U64} {o r : alloc.vec.Vec Std.U8} (h : encode.uvar n o = ok r) :
    Adds (uvar n.val) o r := by
  induction hk : n.val using Nat.strong_induction_on generalizing n o with
  | _ k ih =>
  subst hk
  rw [encode.uvar] at h
  rw [uvar.eq_1]
  split at h
  · next hn =>
    have hn : n.val < 128 := by scalar_tac
    simp only [lift, Std.bind_ok] at h
    have := push_adds h
    rw [cast_u8 (by omega)] at this
    simpa [hn] using this
  · next hn =>
    have hn : ¬ n.val < 128 := by scalar_tac
    simp only [bind_eq_ok, lift, ok_eq_ok] at h
    obtain ⟨m, hm, s, hs, _, rfl, o1, ho, d, hd, h⟩ := h
    have hm : m.val = n.val % 128 := by
      simpa using of_spec (UScalar.rem_spec n (y := 128#u64) (by scalar_tac)) hm
    have hs : s.val = m.val + 128 := by
      simpa using of_spec (UScalar.add_spec (x := m) (y := 128#u64) (by scalar_tac)) hs
    have hd : d.val = n.val / 128 := by
      obtain ⟨m', h1, h2⟩ := UScalar.div_spec n (y := 128#u64) (by scalar_tac)
      rw [hd, ok_eq_ok] at h1; subst h1; simpa using h2
    have h1 := push_adds ho
    rw [cast_u8 (by omega), hs, hm] at h1
    have h2 := ih d.val (by omega) h rfl
    rw [hd] at h2
    simpa [hn] using h1.trans h2

/-! ## The encoder -/

/-- Split a function's result into the results of its steps. -/
macro "run" "at" h:ident : tactic => `(tactic| simp only [bind_eq_ok, lift, ok_eq_ok,
  exists_eq_left', exists_eq_left] at $h:ident)

/-- A tag byte, then the rest. -/
theorem tag {o m r : alloc.vec.Vec Std.U8} {x : Std.U8} {t : UInt8} {b : Bytes}
    (h : alloc.vec.Vec.push o x = ok m) (h' : Adds b m r) (ht : byte x = t := by rfl) :
    Adds (t :: b) o r := ht ▸ (push_adds h).trans h'

theorem tag_only {o r : alloc.vec.Vec Std.U8} {x : Std.U8} {t : UInt8}
    (h : alloc.vec.Vec.push o x = ok r) (ht : byte x = t := by rfl) : Adds [t] o r :=
  ht ▸ push_adds h

theorem bool_adds {b : Bool} {o r : alloc.vec.Vec Std.U8} (h : encode.boolean b o = ok r) :
    Adds (enc b) o r := by
  unfold encode.boolean at h
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at h <;> exact tag_only h

theorem usize_lt (x : Usize) : x.val < 2 ^ UScalarTy.U64.numBits := by
  have h := x.hBounds
  rcases System.Platform.numBits_eq with hp | hp <;>
    simp only [UScalarTy.numBits, hp] at h ⊢ <;> omega

theorem len_val {α : Type} (l : Slice α) : (UScalar.cast .U64 (Slice.len l)).val = l.val.length := by
  rw [UScalar.cast_val_mod_pow_of_inBounds_eq]
  · simp
  · exact usize_lt _

theorem bytes_adds {l : Slice Std.U8} {o r : alloc.vec.Vec Std.U8} (h : encode.bytes l o = ok r) :
    Adds (enc l.val) o r := by
  unfold encode.bytes at h
  run at h
  obtain ⟨o1, h1, h2⟩ := h
  have h1 := uvar_adds h1
  rw [len_val] at h1
  have := h1.trans (extend_adds h2)
  rwa [← encAll_u8] at this

theorem digest_adds {d : Array Std.U8 32#usize} {o r : alloc.vec.Vec Std.U8}
    (h : encode.digest d o = ok r) : Adds (toBytes d.val) o r := by
  unfold encode.digest at h
  run at h
  simpa using extend_adds h

/-- **Lists**: a loop that adds each element, after the count. -/
theorem list_adds {α : Type} [Codec α] {l : Slice α} {f : α → alloc.vec.Vec Std.U8 → Result (alloc.vec.Vec Std.U8)}
    {body : alloc.vec.Vec Std.U8 × Usize → Result (ControlFlow (alloc.vec.Vec Std.U8 × Usize) (alloc.vec.Vec Std.U8))}
    (hf : ∀ {x o r}, f x o = ok r → Adds (enc x) o r)
    (hb : ∀ o i, body (o, i) = if i < Slice.len l then (do
      let x ← Slice.index_usize l i
      let o' ← f x o
      let j ← (i + 1#usize : Result Usize)
      ok (ControlFlow.cont (o', j))) else ok (ControlFlow.done o)) {o o1 r : alloc.vec.Vec Std.U8}
    (h1 : encode.uvar (UScalar.cast .U64 (Slice.len l)) o = ok o1)
    (h : loop body (o1, 0#usize) = ok r) : Adds (enc l.val) o r := by
  have h1 := uvar_adds h1
  rw [len_val] at h1
  exact h1.trans (each_loop (P := fun l o r ↦ Adds (encAll l) o r) adds_nil
    (fun h h' ↦ (hf h).trans h') hb h)

theorem vec_bytes {v : alloc.vec.Vec Std.U8} {o r : alloc.vec.Vec Std.U8}
    (h : encode.bytes v.deref o = ok r) : Adds (enc v) o r := by
  have := bytes_adds h
  rwa [deref_val] at this

theorem name_adds {n : ce.Name} {o r : alloc.vec.Vec Std.U8} (h : encode.name n o = ok r) :
    Adds (enc n) o r := by
  induction n generalizing o r with
  | Anonymous => rw [encode.name] at h; exact tag_only h
  | Str p s ih =>
    rw [encode.name] at h; run at h
    obtain ⟨o1, h1, o2, h2, h3⟩ := h
    exact tag h1 ((ih h2).trans (vec_bytes h3))
  | Num p i ih =>
    rw [encode.name] at h; run at h
    obtain ⟨o1, h1, o2, h2, h3⟩ := h
    exact tag h1 ((ih h2).trans (uvar_adds h3))

theorem names_adds {l : Slice ce.Name} {o r : alloc.vec.Vec Std.U8} (h : encode.names l o = ok r) :
    Adds (enc l.val) o r := by
  unfold encode.names at h; run at h
  obtain ⟨o1, h1, h2⟩ := h
  exact list_adds name_adds (fun o i ↦ rfl) h1 h2

theorem vec_names {v : alloc.vec.Vec ce.Name} {o r : alloc.vec.Vec Std.U8}
    (h : encode.names v.deref o = ok r) : Adds (enc v) o r := by
  have := names_adds h
  rwa [deref_val] at this

theorem level_adds {l : ce.Level} {o r : alloc.vec.Vec Std.U8} (h : encode.level l o = ok r) :
    Adds (enc l) o r := by
  induction l generalizing o r with
  | Zero => rw [encode.level] at h; exact tag_only h
  | Succ a ih =>
    rw [encode.level] at h; run at h
    obtain ⟨o1, h1, h2⟩ := h
    exact tag h1 (ih h2)
  | Max a b iha ihb | IMax a b iha ihb =>
    rw [encode.level] at h; run at h
    obtain ⟨o1, h1, o2, h2, h3⟩ := h
    exact tag h1 ((iha h2).trans (ihb h3))
  | Param n =>
    rw [encode.level] at h; run at h
    obtain ⟨o1, h1, h2⟩ := h
    exact tag h1 (name_adds h2)

theorem levels_adds {l : alloc.vec.Vec ce.Level} {o r : alloc.vec.Vec Std.U8}
    (h : encode.levels l.deref o = ok r) : Adds (enc l) o r := by
  unfold encode.levels at h; run at h
  obtain ⟨o1, h1, h2⟩ := h
  have := list_adds level_adds (fun o i ↦ rfl) h1 h2
  rwa [deref_val] at this

theorem literal_adds {l : ce.Literal} {o r : alloc.vec.Vec Std.U8} (h : encode.literal l o = ok r) :
    Adds (enc l) o r := by
  unfold encode.literal at h
  cases l <;> run at h <;> obtain ⟨o1, h1, h2⟩ := h <;> exact tag h1 (vec_bytes h2)

theorem child_adds {c : Std.U32} {o r : alloc.vec.Vec Std.U8} (h : encode.child c o = ok r) :
    Adds (enc c.val) o r := by
  unfold encode.child at h; run at h
  have := uvar_adds h
  rwa [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)] at this

theorem node_adds {n : ce.Node} {o r : alloc.vec.Vec Std.U8} (h : encode.node n o = ok r) :
    Adds (enc n) o r := by
  unfold encode.node at h
  cases n with
  | BVar i => run at h; obtain ⟨o1, h1, h2⟩ := h; exact tag h1 (uvar_adds h2)
  | «Sort» l => run at h; obtain ⟨o1, h1, h2⟩ := h; exact tag h1 (level_adds h2)
  | Lit l => run at h; obtain ⟨o1, h1, h2⟩ := h; exact tag h1 (literal_adds h2)
  | Const n us =>
    run at h; obtain ⟨o1, h1, o2, h2, h3⟩ := h
    exact tag h1 ((name_adds h2).trans (levels_adds h3))
  | App a b | Lam a b | Forall a b =>
    run at h; obtain ⟨o1, h1, o2, h2, h3⟩ := h
    exact tag h1 ((child_adds h2).trans (child_adds h3))
  | Let t v b nd =>
    run at h; obtain ⟨o1, h1, o2, h2, o3, h3, o4, h4, h5⟩ := h
    exact tag h1 ((((child_adds h2).trans (child_adds h3)).trans (child_adds h4)).trans (bool_adds h5))
  | Proj s i x =>
    run at h; obtain ⟨o1, h1, o2, h2, o3, h3, h4⟩ := h
    exact tag h1 (((name_adds h2).trans (uvar_adds h3)).trans (child_adds h4))

theorem enc_expr (e : ce.Expr) : enc e = enc e.nodes.val := by
  have : ∀ l : List ce.Node, encAll (l.map nodeOf) = encAll l := fun l ↦ by
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.map_cons, encAll, encAll, ih]; rfl
  show enc (e.nodes.val.map nodeOf).length ++ encAll (e.nodes.val.map nodeOf) = _
  rw [this, List.length_map]; rfl

theorem expr_adds {e : ce.Expr} {o r : alloc.vec.Vec Std.U8} (h : encode.expr e o = ok r) :
    Adds (enc e) o r := by
  unfold encode.expr at h; run at h
  obtain ⟨o1, h1, h2⟩ := h
  rw [enc_expr]
  exact list_adds (l := e.nodes.slice) node_adds (fun o i ↦ rfl) h1 h2

theorem const_adds {c : ce.ConstVal} {o r : alloc.vec.Vec Std.U8} (h : encode.const_val c o = ok r) :
    Adds (enc c) o r := by
  unfold encode.const_val at h; run at h
  obtain ⟨o1, h1, o2, h2, h3⟩ := h
  exact ((name_adds h1).trans (vec_names h2)).trans (expr_adds h3)

theorem u32_adds {n : Std.U32} {o r : alloc.vec.Vec Std.U8} (h : encode.u32_le n o = ok r) :
    Adds (enc (UInt32.ofNat n.val)) o r := by
  unfold encode.u32_le at h; run at h
  obtain ⟨a, ha, o1, h1, b, hb, b', hb', o2, h2, c, hc, c', hc', o3, h3, d, hd, h4⟩ := h
  have rem {x y z : Std.U32} (hz : y.val ≠ 0) (h : (x % y : Result Std.U32) = ok z) :
      z.val = x.val % y.val := by
    simpa using of_spec (UScalar.rem_spec x hz) h
  have div {x y z : Std.U32} (hz : y.val ≠ 0) (h : (x / y : Result Std.U32) = ok z) :
      z.val = x.val / y.val := by
    obtain ⟨m, e1, e2⟩ := UScalar.div_spec x hz
    rw [h, ok_eq_ok] at e1; exact e1 ▸ e2
  have cast {x : Std.U32} (h : x.val < 256) : byte (UScalar.cast .U8 x) = x.val.toUInt8 := by
    have : (UScalar.cast .U8 x).val = x.val :=
      UScalar.cast_val_mod_pow_of_inBounds_eq .U8 x (by simpa using h)
    simp only [byte, this]
  have hn : n.val < 4294967296 := by scalar_tac
  have ha := rem (by simp) ha
  have hb := div (by simp) hb
  have hb' := rem (by simp) hb'
  have hc := div (by simp) hc
  have hc' := rem (by simp) hc'
  have hd := div (by simp) hd
  simp only [UScalar.ofNatCore_val_eq] at ha hb hb' hc hc' hd
  have key := (((push_adds h1).trans (push_adds h2)).trans (push_adds h3)).trans (push_adds h4)
  rw [cast (by omega), cast (by omega), cast (by omega), cast (by omega)] at key
  convert key using 1
  simp only [enc, u32, List.cons_append, List.nil_append, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [← UInt8.toNat_inj] <;>
    simp [Nat.shiftRight_eq_div_pow] <;> omega

theorem hints_adds {x : ce.Hints} {o r : alloc.vec.Vec Std.U8} (h : encode.hints x o = ok r) :
    Adds (enc x) o r := by
  unfold encode.hints at h
  cases x with
  | Regular n =>
    run at h
    obtain ⟨o1, h1, h2⟩ := h
    exact tag h1 (u32_adds h2)
  | _ => exact tag_only h

theorem safety_adds {x : ce.Safety} {o r : alloc.vec.Vec Std.U8} (h : encode.safety x o = ok r) :
    Adds (enc x) o r := by
  unfold encode.safety at h; cases x <;> exact tag_only h

/-- A step of a loop, whose body does several things with an element. -/
theorem ctors_adds {l : alloc.vec.Vec ce.Ctor} {o r : alloc.vec.Vec Std.U8}
    (h : encode.ctors l.deref o = ok r) : Adds (enc l) o r := by
  unfold encode.ctors at h; run at h
  obtain ⟨o1, h1, h2⟩ := h
  have := list_adds (f := fun (c : ce.Ctor) o ↦ do let o ← encode.name c.name o; encode.expr c.ty o)
    (fun {x o r} h ↦ by
      run at h
      obtain ⟨o1, h1, h2⟩ := h
      exact (name_adds h1).trans (expr_adds h2))
    (fun o i ↦ by simp only [encode.ctors_loop.body, Std.bind_assoc]) h1 h2
  rwa [deref_val] at this

theorem types_adds {l : alloc.vec.Vec ce.IndType} {o r : alloc.vec.Vec Std.U8}
    (h : encode.ind_types l.deref o = ok r) : Adds (enc l) o r := by
  unfold encode.ind_types at h; run at h
  obtain ⟨o1, h1, h2⟩ := h
  have := list_adds (f := fun (t : ce.IndType) o ↦ do
      let o ← encode.name t.name o
      let o ← encode.expr t.ty o
      encode.ctors t.ctors.deref o)
    (fun {x o r} h ↦ by
      run at h
      obtain ⟨o1, h1, o2, h2, h3⟩ := h
      exact ((name_adds h1).trans (expr_adds h2)).trans (ctors_adds h3))
    (fun o i ↦ by simp only [encode.ind_types_loop.body, Std.bind_assoc]) h1 h2
  rwa [deref_val] at this

theorem statement_adds {k : ce.StmtKind} {c : ce.ConstVal} {o r : alloc.vec.Vec Std.U8}
    (h : encode.statement k c o = ok r) : Adds (enc (ce.Decl.Stmt k c)) o r := by
  unfold encode.statement at h; run at h
  obtain ⟨o1, h1, o2, h2, h3⟩ := h
  have hk : Adds (enc k) o1 o2 := by cases k <;> exact tag_only h2
  exact tag h1 (hk.trans (const_adds h3))

/-- **Declarations**: `decl` writes `CE(d)`. -/
theorem decl_adds {d : ce.Decl} {o r : alloc.vec.Vec Std.U8} (h : encode.decl d o = ok r) :
    Adds (enc d) o r := by
  unfold encode.decl at h
  cases d with
  | Axiom c u =>
    run at h
    obtain ⟨o1, h1, o2, h2, h3⟩ := h
    exact tag h1 ((const_adds h2).trans (bool_adds h3))
  | Defn c v hs s all =>
    run at h
    obtain ⟨o1, h1, o2, h2, o3, h3, o4, h4, o5, h5, h6⟩ := h
    exact tag h1 ((((const_adds h2).trans (expr_adds h3)).trans (hints_adds h4)).trans
      (safety_adds h5) |>.trans (vec_names h6))
  | Thm c v all =>
    run at h
    obtain ⟨o1, h1, o2, h2, o3, h3, h4⟩ := h
    exact tag h1 (((const_adds h2).trans (expr_adds h3)).trans (vec_names h4))
  | Opaque c v u all =>
    run at h
    obtain ⟨o1, h1, o2, h2, o3, h3, o4, h4, h5⟩ := h
    exact tag h1 ((((const_adds h2).trans (expr_adds h3)).trans (bool_adds h4)).trans (vec_names h5))
  | Quot => exact tag_only h
  | Induct ls n ts u =>
    run at h
    obtain ⟨o1, h1, o2, h2, o3, h3, o4, h4, h5⟩ := h
    exact tag h1 ((((vec_names h2).trans (uvar_adds h3)).trans (types_adds h4)).trans (bool_adds h5))
  | Stmt k c => exact statement_adds h

theorem header_adds {d : ce.Decl} {o r : alloc.vec.Vec Std.U8} (h : encode.header d o = ok r) :
    Adds (enc (DeclForm.header d)) o r := by
  unfold encode.header at h
  cases d with
  | Thm c v all => exact statement_adds h
  | Defn c v hs s all =>
    cases s
    · exact statement_adds h
    all_goals exact decl_adds h
  | Opaque c v u all =>
    cases u
    · exact statement_adds (by simpa using h)
    · exact decl_adds (d := .Opaque c v true all) (by simpa using h)
  | _ => exact decl_adds h

theorem entry_adds {d : ce.Decl} {o r : alloc.vec.Vec Std.U8} (h : encode.entry d o = ok r) :
    Adds (enc (DeclForm.entry d)) o r := by
  unfold encode.entry at h
  cases d with
  | Thm c v all => exact statement_adds h
  | _ => exact decl_adds h

/-! ## Journals -/

theorem source_adds {n : Usize} {a : Array Std.U8 n} {o r : alloc.vec.Vec Std.U8}
    (h : alloc.vec.Vec.extend_from_slice core.clone.CloneU8 o a.to_slice = ok r) : Adds (enc a) o r := by
  show Adds (toBytes a.val) o r
  simpa using extend_adds h

theorem kernel_adds {k : KId} {o r : alloc.vec.Vec Std.U8} (h : encode.kernel_id k o = ok r) :
    Adds (enc k) o r := by
  unfold encode.kernel_id at h; run at h
  obtain ⟨o1, h1, o2, h2, o3, h3, o4, h4, h5⟩ := h
  exact ((((vec_bytes h1).trans (vec_bytes h2)).trans (source_adds h3)).trans
    (digest_adds h4)).trans (digest_adds h5)

theorem kernels_adds {l : alloc.vec.Vec KId} {o r : alloc.vec.Vec Std.U8}
    (h : encode.kernel_ids l.deref o = ok r) : Adds (enc l) o r := by
  unfold encode.kernel_ids at h; run at h
  obtain ⟨o1, h1, h2⟩ := h
  have := list_adds kernel_adds (fun o i ↦ rfl) h1 h2
  rwa [deref_val] at this

theorem use_adds {u : data.Use D32 Mod} {o r : alloc.vec.Vec Std.U8} (h : encode.one_use u o = ok r) :
    Adds (enc u) o r := by
  unfold encode.one_use at h; run at h
  obtain ⟨o1, h1, o2, h2, h3⟩ := h
  exact ((digest_adds h1).trans (vec_bytes h2)).trans (digest_adds h3)

theorem uses_adds {l : alloc.vec.Vec (data.Use D32 Mod)} {o r : alloc.vec.Vec Std.U8}
    (h : encode.uses l.deref o = ok r) : Adds (enc l) o r := by
  unfold encode.uses at h; run at h
  obtain ⟨o1, h1, h2⟩ := h
  have := list_adds use_adds (fun o i ↦ rfl) h1 h2
  rwa [deref_val] at this

theorem size_adds {n : Usize} {o r : alloc.vec.Vec Std.U8}
    (h : encode.uvar (UScalar.cast .U64 n) o = ok r) : Adds (enc n.val) o r := by
  have := uvar_adds h
  rwa [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (usize_lt n)] at this

/-- **Journals**: `journal` writes `CE(J)`. -/
theorem journal_adds {j : Jr} {o r : alloc.vec.Vec Std.U8} (h : encode.journal j o = ok r) :
    Adds (enc j) o r := by
  unfold encode.journal at h; run at h
  obtain ⟨o0, h0, o1, h1, o2, h2, o3, h3, o4, h4, o5, h5, o6, h6, o7, h7, o8, h8, o9, h9, h10⟩ := h
  have hm : Adds magic o o0 := by
    have := extend_adds h0
    exact this
  exact (((((((((hm.trans (digest_adds h1)).trans (kernels_adds h2)).trans (digest_adds h3)).trans
    (digest_adds h4)).trans (uses_adds h5)).trans (vec_bytes h6)).trans (bool_adds h7)).trans
    (vec_bytes h8)).trans (digest_adds h9)).trans (size_adds h10)

end MarginCore
