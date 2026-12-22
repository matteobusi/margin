/-
# Proofs: the syntax functions

The functions of `core/src/ce.rs` compute what `Real/CE.lean` defines.
-/
module

public import MarginCore.Proofs.Encode

@[expose] public section

namespace MarginCore

open Aeneas Aeneas.Std Result ControlFlow
open MarginModel MarginModel.Formats
open margin_core

/-! ## Texts and names -/

theorem copy_bytes_ok {s : Slice Std.U8} {r : alloc.vec.Vec Std.U8} (h : ce.copy_bytes s = ok r) :
    r.val = s.val := by
  unfold ce.copy_bytes at h
  simpa using extend_ok h

theorem bytes_eq_ok {a b : Slice Std.U8} {r : Bool} (h : ce.bytes_eq a b = ok r) :
    r = true ↔ a.val = b.val := by
  unfold ce.bytes_eq at h
  by_cases hl : Slice.len a = Slice.len b
  swap
  · simp only [bne_iff_ne, ne_eq, hl, not_false_eq_true, ↓reduceIte, ok_eq_ok] at h
    subst h
    simp only [Bool.false_eq_true, false_iff]
    exact fun e ↦ hl (by apply usize_ext; simp [e])
  · simp only [hl, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
    have hlen : a.val.length = b.val.length := by simpa using congrArg UScalar.val hl
    have key := search_loop (n := Slice.len a) (b := true)
      (g := fun i ↦ do let x ← Slice.index_usize a i; let y ← Slice.index_usize b i; ok (x == y))
      (body := ce.bytes_eq_loop.body a b) (fun i ↦ by
        simp only [ce.bytes_eq_loop.body, Std.bind_assoc, Std.bind_ok]
        split
        · refine bind_congr fun x ↦ bind_congr fun y ↦ ?_
          by_cases hxy : x = y <;> simp [hxy]
        · rfl) 0#usize
    have h : loop (ce.bytes_eq_loop.body a b) 0#usize = ok r := h
    cases r with
    | true =>
      simp only [true_iff]
      refine List.ext_getElem? fun i ↦ ?_
      by_cases hi : i < a.val.length
      · have h1 := key.1.1 h (Usize.ofNatCore i (by have := a.property; scalar_tac)) (by simp)
          (by simpa using hi)
        simp only [bind_eq_ok, index_ok, ok_eq_ok, beq_iff_eq] at h1
        obtain ⟨x, hx, y, hy, rfl⟩ := h1
        change a.val[i]? = some x at hx
        change b.val[i]? = some x at hy
        rw [hx, hy]
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    | false =>
      simp only [Bool.false_eq_true, false_iff]
      obtain ⟨j, -, -, hg⟩ := key.2 h
      simp only [bind_eq_ok, index_ok, ok_eq_ok] at hg
      obtain ⟨x, hx, y, hy, hxy⟩ := hg
      intro e
      rw [e, hy] at hx
      cases hx
      simp at hxy

theorem vec_eq_ok {a b : alloc.vec.Vec Std.U8} {r : Bool} (h : ce.bytes_eq a.deref b.deref = ok r) :
    r = true ↔ a = b := by
  rw [bytes_eq_ok h, deref_val, deref_val]
  exact vec_val_inj.eq_iff

theorem name_eq_ok {a b : ce.Name} {r : Bool} (h : ce.name_eq a b = ok r) : r = true ↔ a = b := by
  induction a generalizing b with
  | Anonymous => rw [ce.name_eq.eq_def] at h; cases b <;> simp_all
  | Str p s ih =>
    rw [ce.name_eq.eq_def] at h
    cases b with
    | Str q t =>
      run at h
      obtain ⟨b1, h1, h⟩ := h
      have h1 := vec_eq_ok h1
      cases b1
      · simp only [Bool.false_eq_true, ↓reduceIte, ok_eq_ok, false_iff] at h h1
        subst h; simp [h1]
      · simp only [↓reduceIte, true_iff] at h h1
        subst h1; simp [ih h]
    | _ => simp_all
  | Num p i ih =>
    rw [ce.name_eq.eq_def] at h
    cases b with
    | Num q j =>
      by_cases hij : i = j
      · simp only [hij, ↓reduceIte] at h; simp [ih h, hij]
      · simp only [hij, ↓reduceIte, ok_eq_ok] at h; subst h; simp [hij]
    | _ => simp_all

theorem copy_name_ok {n r : ce.Name} (h : ce.copy_name n = ok r) : r = n := by
  induction n generalizing r with
  | Anonymous => rw [ce.copy_name] at h; simpa using h.symm
  | Str p s ih =>
    rw [ce.copy_name] at h; run at h
    obtain ⟨p', hp, s', hs, rfl⟩ := h
    have := copy_bytes_ok hs
    rw [deref_val] at this
    rw [ih hp, vec_val_inj this]
  | Num p i ih =>
    rw [ce.copy_name] at h; run at h
    obtain ⟨p', hp, rfl⟩ := h
    rw [ih hp]

theorem text_ok {v : alloc.vec.Vec Std.U8} {t : String} (h : toBytes v.val = utf8 t) : v = text t := by
  have hl : ((utf8 t).map ofByte).length ≤ Usize.max := by
    have h1 := congrArg List.length h
    have h2 : v.val.length ≤ Usize.max := v.slice.property
    simp only [toBytes_length, List.length_map] at h1 ⊢
    omega
  refine vec_val_inj (toBytes_inj ?_)
  have : (text t).val = (utf8 t).map ofByte := by
    unfold text; rw [dite_eq_left hl]; exact Slice.from_val _ _
  show toBytes v.val = toBytes (text t).val
  rw [h, this, toBytes, List.map_map]
  exact (List.map_id'' (fun b ↦ byte_ofByte b) _).symm

/-- `n.t`, for a text `t` written as bytes. -/
theorem dot_ok {n r : ce.Name} {s : Slice Std.U8} {t : String} (h : ce.dot n s = ok r)
    (ht : toBytes s.val = utf8 t := by decide +kernel) : r = CE.dot n t := by
  unfold ce.dot at h; run at h
  obtain ⟨v, hv, rfl⟩ := h
  rw [CE.dot, text_ok (v := v) (t := t) (by rw [copy_bytes_ok hv, ht])]

theorem top_ok {r : ce.Name} {s : Slice Std.U8} {t : String} (h : ce.top s = ok r)
    (ht : toBytes s.val = utf8 t := by decide +kernel) : r = CE.top t := dot_ok h ht

theorem has_name_ok {n : ce.Name} {l : Slice ce.Name} {r : Bool} (h : ce.has_name n l = ok r) :
    r = true ↔ n ∈ l.val := by
  have key := search_loop (n := Slice.len l) (b := false)
    (g := fun i ↦ do let x ← Slice.index_usize l i; ce.name_eq n x)
    (body := ce.has_name_loop.body n l) (fun i ↦ by
      simp only [ce.has_name_loop.body, Std.bind_assoc]
      split
      · refine bind_congr fun x ↦ bind_congr fun b ↦ ?_
        cases b <;> simp
      · rfl) 0#usize
  have h : loop (ce.has_name_loop.body n l) 0#usize = ok r := h
  cases r with
  | false =>
    simp only [Bool.false_eq_true, false_iff]
    intro hn
    obtain ⟨i, hi, hx⟩ := List.mem_iff_getElem.1 hn
    have h1 := key.1.1 h (Usize.ofNatCore i (by have := l.property; scalar_tac)) (by simp)
      (by simpa using hi)
    simp only [bind_eq_ok, index_ok] at h1
    obtain ⟨x, hx', h1⟩ := h1
    have := name_eq_ok h1
    change l.val[i]? = some x at hx'
    simp only [List.getElem?_eq_getElem hi, Option.some.injEq] at hx'
    simp [← hx', hx] at this
  | true =>
    simp only [true_iff]
    obtain ⟨j, -, -, hg⟩ := key.2 h
    simp only [bind_eq_ok, index_ok] at hg
    obtain ⟨x, hx, hg⟩ := hg
    have := (name_eq_ok hg).1 rfl
    exact this ▸ List.mem_of_getElem? hx

/-! ## What a declaration defines -/

/-- `r` is `o` with the elements `l` added. -/
theorem flat_loop {α : Type} {l : Slice α} {f : α → alloc.vec.Vec ce.Name → Result (alloc.vec.Vec ce.Name)}
    {g : α → List ce.Name}
    {body : alloc.vec.Vec ce.Name × Usize → Result (ControlFlow (alloc.vec.Vec ce.Name × Usize) (alloc.vec.Vec ce.Name))}
    (hf : ∀ {x o r}, f x o = ok r → r.val = o.val ++ g x)
    (hb : ∀ o i, body (o, i) = if i < Slice.len l then (do
      let x ← Slice.index_usize l i
      let o' ← f x o
      let j ← (i + 1#usize : Result Usize)
      ok (ControlFlow.cont (o', j))) else ok (ControlFlow.done o)) {o r : alloc.vec.Vec ce.Name}
    (h : loop body (o, 0#usize) = ok r) : r.val = o.val ++ l.val.flatMap g :=
  each_loop (P := fun l o r ↦ r.val = o.val ++ l.flatMap g) (by simp)
    (fun h h' ↦ by rw [h', hf h]; simp) hb h

theorem type_names_ok {l : Slice ce.IndType} {o r : alloc.vec.Vec ce.Name}
    (h : ce.add_type_names l o = ok r) : r.val = o.val ++ l.val.map (·.name) := by
  have := flat_loop (l := l) (f := fun (t : ce.IndType) o ↦ do let n ← ce.copy_name t.name; alloc.vec.Vec.push o n)
    (g := fun t ↦ [t.name]) (fun h ↦ by
      run at h
      obtain ⟨n, hn, h⟩ := h
      rw [push_ok h, copy_name_ok hn])
    (fun o i ↦ by simp only [ce.add_type_names_loop.body, Std.bind_assoc]) h
  rw [this, ← List.map_eq_flatMap]

theorem ctor_names_ok {l : alloc.vec.Vec ce.Ctor} {o r : alloc.vec.Vec ce.Name}
    (h : ce.add_ctor_names l.deref o = ok r) : r.val = o.val ++ l.val.map (·.name) := by
  have := flat_loop (l := l.deref) (f := fun (t : ce.Ctor) o ↦ do let n ← ce.copy_name t.name; alloc.vec.Vec.push o n)
    (g := fun t ↦ [t.name]) (fun h ↦ by
      run at h
      obtain ⟨n, hn, h⟩ := h
      rw [push_ok h, copy_name_ok hn])
    (fun o i ↦ by simp only [ce.add_ctor_names_loop.body, Std.bind_assoc]) h
  rw [this, ← List.map_eq_flatMap, deref_val]

theorem all_ctor_names_ok {l : Slice ce.IndType} {o r : alloc.vec.Vec ce.Name}
    (h : ce.add_all_ctor_names l o = ok r) :
    r.val = o.val ++ l.val.flatMap (·.ctors.val.map (·.name)) :=
  flat_loop (f := fun (t : ce.IndType) o ↦ ce.add_ctor_names t.ctors.deref o) ctor_names_ok
    (fun _ _ ↦ rfl) h

theorem rec_names_ok {l : Slice ce.IndType} {o r : alloc.vec.Vec ce.Name}
    (h : ce.add_rec_names l o = ok r) : r.val = o.val ++ l.val.map (CE.dot ·.name "rec") := by
  have := flat_loop (l := l) (f := fun (t : ce.IndType) o ↦ do
      let n ← ce.copy_name t.name
      let s ← lift (Array.to_slice (Array.make 3#usize [ 114#u8, 101#u8, 99#u8 ]))
      let n ← ce.dot n s
      alloc.vec.Vec.push o n)
    (g := fun t ↦ [CE.dot t.name "rec"]) (fun h ↦ by
      run at h
      obtain ⟨n, hn, m, hm, h⟩ := h
      rw [push_ok h, dot_ok (t := "rec") hm, copy_name_ok hn])
    (fun o i ↦ by simp only [ce.add_rec_names_loop.body, Std.bind_assoc]) h
  rw [this, ← List.map_eq_flatMap]

theorem new_val {α : Type} : (alloc.vec.Vec.new α).val = [] := by simp

theorem key_ok {d : ce.Decl} {n : ce.Name} (h : ce.key d = ok n) : n = CE.key d := by
  unfold ce.key at h
  cases d with
  | Quot => run at h; exact top_ok h
  | Induct ls k ts u =>
    simp only at h
    by_cases hts : alloc.vec.Vec.len ts = 0#usize
    · simp only [hts, ↓reduceIte, ok_eq_ok] at h
      have : ts.val = [] := List.eq_nil_of_length_eq_zero (by simpa using congrArg UScalar.val hts)
      simp [CE.key, CE.names, this, h]
    · simp only [hts, ↓reduceIte, bind_eq_ok, vec_index_ok] at h
      obtain ⟨t, ht, h⟩ := h
      rw [copy_name_ok h]
      cases hv : ts.val with
      | nil => simp [hv] at ht
      | cons a l => simp [hv] at ht; simp [CE.key, CE.names, hv, ht]
  | _ => exact copy_name_ok h

theorem names_ok {d : ce.Decl} {l : alloc.vec.Vec ce.Name} (h : ce.names d = ok l) :
    l.val = CE.names d := by
  unfold ce.names at h
  cases d with
  | Quot =>
    run at h
    obtain ⟨a, ha, o1, h1, b, hb, b', hb', o2, h2, c, hc, c', hc', o3, h3, e, he, e', he', h4⟩ := h
    rw [push_ok h4, push_ok h3, push_ok h2, push_ok h1, dot_ok (t := "ind") he', dot_ok (t := "lift") hc',
      dot_ok (t := "mk") hb', top_ok (t := "Quot") he, top_ok (t := "Quot") hc, top_ok (t := "Quot") hb,
      top_ok (t := "Quot") ha]
    simp [CE.names]
  | Induct ls k ts u =>
    run at h
    obtain ⟨o1, h1, o2, h2, h3⟩ := h
    rw [rec_names_ok h3, all_ctor_names_ok h2, type_names_ok h1]
    simp [CE.names]
  | _ =>
    run at h
    obtain ⟨n, hn, h⟩ := h
    rw [push_ok h, key_ok hn]
    simp [CE.key, CE.names]

/-! ## What a declaration mentions -/

/-- `r` has the names of `o`, and `l`. -/
def Has (l : List ce.Name) (o r : alloc.vec.Vec ce.Name) : Prop := ∀ n, n ∈ r.val ↔ n ∈ o.val ∨ n ∈ l

theorem Has.trans {a b : List ce.Name} {o m r : alloc.vec.Vec ce.Name} (h : Has a o m) (h' : Has b m r) :
    Has (a ++ b) o r := fun n ↦ by rw [h', h, List.mem_append, or_assoc]

theorem has_nil (o : alloc.vec.Vec ce.Name) : Has [] o o := by simp [Has]

theorem add_name_ok {n : ce.Name} {o r : alloc.vec.Vec ce.Name} (h : ce.add_name n o = ok r) :
    Has [n] o r := by
  unfold ce.add_name at h; run at h
  obtain ⟨b, hb, h⟩ := h
  have hb := has_name_ok hb
  rw [deref_val] at hb
  intro m
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, bind_eq_ok] at h
    obtain ⟨n', hn, h⟩ := h
    rw [push_ok h, copy_name_ok hn]; simp
  · simp only [↓reduceIte, ok_eq_ok, true_iff] at h hb
    subst h
    simp only [List.mem_singleton]
    exact ⟨.inl, fun h ↦ h.elim id (· ▸ hb)⟩

theorem expr_refs_ok {e : ce.Expr} {o r : alloc.vec.Vec ce.Name} (h : ce.add_refs e o = ok r) :
    Has (CE.exprRefs e) o r := by
  induction e generalizing o r with
  | BVar i => rw [ce.add_refs.eq_def] at h; run at h; exact h ▸ has_nil o
  | «Sort» l => rw [ce.add_refs.eq_def] at h; run at h; exact h ▸ has_nil o
  | Const n us => rw [ce.add_refs.eq_def] at h; exact add_name_ok h
  | App f a ihf iha =>
    rw [ce.add_refs.eq_def] at h; run at h
    obtain ⟨o1, h1, h2⟩ := h
    exact (ihf h1).trans (iha h2)
  | Lam n t b bi iht ihb | Forall n t b bi iht ihb =>
    rw [ce.add_refs.eq_def] at h; run at h
    obtain ⟨o1, h1, h2⟩ := h
    exact (iht h1).trans (ihb h2)
  | Let n t v b nd iht ihv ihb =>
    rw [ce.add_refs.eq_def] at h; run at h
    obtain ⟨o1, h1, o2, h2, h3⟩ := h
    exact ((iht h1).trans (ihv h2)).trans (ihb h3)
  | Lit l =>
    rw [ce.add_refs.eq_def] at h
    cases l with
    | Nat v =>
      run at h
      obtain ⟨n, hn, h⟩ := h
      have := add_name_ok h
      rwa [top_ok (t := "Nat") hn] at this
    | Str v =>
      run at h
      obtain ⟨n, hn, h⟩ := h
      have := add_name_ok h
      rwa [top_ok (t := "String") hn] at this
  | Proj s i x ih =>
    rw [ce.add_refs.eq_def] at h; run at h
    obtain ⟨o1, h1, h2⟩ := h
    exact (add_name_ok h1).trans (ih h2)

theorem has_loop {α : Type} {l : Slice α} {f : α → alloc.vec.Vec ce.Name → Result (alloc.vec.Vec ce.Name)}
    {g : α → List ce.Name}
    {body : alloc.vec.Vec ce.Name × Usize → Result (ControlFlow (alloc.vec.Vec ce.Name × Usize) (alloc.vec.Vec ce.Name))}
    (hf : ∀ {x o r}, f x o = ok r → Has (g x) o r)
    (hb : ∀ o i, body (o, i) = if i < Slice.len l then (do
      let x ← Slice.index_usize l i
      let o' ← f x o
      let j ← (i + 1#usize : Result Usize)
      ok (ControlFlow.cont (o', j))) else ok (ControlFlow.done o)) {o r : alloc.vec.Vec ce.Name}
    (h : loop body (o, 0#usize) = ok r) : Has (l.val.flatMap g) o r :=
  each_loop (P := fun l o r ↦ Has (l.flatMap g) o r) has_nil
    (fun h h' ↦ by rw [List.flatMap_cons]; exact (hf h).trans h') hb h

theorem ctor_refs_ok {l : alloc.vec.Vec ce.Ctor} {o r : alloc.vec.Vec ce.Name}
    (h : ce.add_ctor_refs l.deref o = ok r) : Has (l.val.flatMap (CE.exprRefs ·.ty)) o r := by
  have := has_loop (l := l.deref) (f := fun (c : ce.Ctor) o ↦ ce.add_refs c.ty o) expr_refs_ok (fun _ _ ↦ rfl) h
  rwa [deref_val] at this

theorem type_refs_ok {l : alloc.vec.Vec ce.IndType} {o r : alloc.vec.Vec ce.Name}
    (h : ce.add_type_refs l.deref o = ok r) :
    Has (l.val.flatMap fun t ↦ CE.exprRefs t.ty ++ t.ctors.val.flatMap (CE.exprRefs ·.ty)) o r := by
  have := has_loop (l := l.deref) (f := fun (t : ce.IndType) o ↦ do
      let o ← ce.add_refs t.ty o
      ce.add_ctor_refs t.ctors.deref o)
    (fun h ↦ by
      run at h
      obtain ⟨o1, h1, h2⟩ := h
      exact (expr_refs_ok h1).trans (ctor_refs_ok h2))
    (fun o i ↦ by simp only [ce.add_type_refs_loop.body, Std.bind_assoc]) h
  rwa [deref_val] at this

theorem without_ok {l own : Slice ce.Name} {r : alloc.vec.Vec ce.Name} (h : ce.without l own = ok r) :
    ∀ n, n ∈ r.val ↔ n ∈ l.val ∧ n ∉ own.val := by
  classical
  have := has_loop (l := l) (f := fun n o ↦ do
      let b ← ce.has_name n own
      if b then ok o else do let n1 ← ce.copy_name n; alloc.vec.Vec.push o n1)
    (g := fun n ↦ if n ∈ own.val then [] else [n])
    (fun {x o r} h ↦ by
      run at h
      obtain ⟨b, hb, h⟩ := h
      have hb := has_name_ok hb
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, bind_eq_ok, false_iff] at h hb
        obtain ⟨n', hn, h⟩ := h
        intro m
        rw [push_ok h, copy_name_ok hn, ite_eq_right hb]; simp
      · simp only [↓reduceIte, ok_eq_ok, true_iff] at h hb
        rw [ite_eq_left hb]; exact h ▸ has_nil o)
    (fun o i ↦ by simp only [ce.without_loop.body, Std.bind_assoc]) h
  intro n
  rw [this n, new_val]
  simp only [List.not_mem_nil, List.mem_flatMap, false_or]
  constructor
  · rintro ⟨m, hm, h⟩; split at h <;> simp at h; subst h; exact ⟨hm, ‹_›⟩
  · rintro ⟨hn, ho⟩; exact ⟨n, hn, by simp [ho]⟩

theorem refs_ok {d : ce.Decl} {l : alloc.vec.Vec ce.Name} (h : ce.refs d = ok l) :
    ∀ n, n ∈ l.val ↔ n ∈ CE.refs d := by
  have start {m : List ce.Name} {r : alloc.vec.Vec ce.Name} (h : Has m (.new _) r) :
      ∀ n, n ∈ r.val ↔ n ∈ m := fun n ↦ by simpa using h n
  unfold ce.refs at h
  cases d with
  | Axiom c u => exact start (expr_refs_ok h)
  | Stmt k c => exact start (expr_refs_ok h)
  | Quot =>
    run at h
    obtain ⟨n, hn, h⟩ := h
    rw [push_ok h, top_ok (t := "Eq") hn]; simp [CE.refs]
  | Induct ls k ts u =>
    run at h
    obtain ⟨o, ho, ns, hns, h⟩ := h
    intro n
    rw [without_ok h, deref_val, deref_val, start (type_refs_ok ho), names_ok hns]
    simp only [CE.refs, List.mem_filter, decide_eq_true_eq]
  | _ =>
    run at h
    obtain ⟨o, h1, h2⟩ := h
    exact start ((expr_refs_ok h1).trans (expr_refs_ok h2))

/-! ## Kinds, and the names that the protocol fixes -/

theorem is_safe_ok {d : ce.Decl} {b : Bool} (h : ce.is_safe d = ok b) : b = CE.safe d := by
  unfold ce.is_safe at h
  cases d with
  | Defn c v hs s all => cases s <;> simpa [CE.safe] using h.symm
  | _ => simpa [CE.safe] using h.symm

theorem is_statement_ok {d : ce.Decl} (h : ce.is_statement d = ok true) : CE.isStmt d = true := by
  unfold ce.is_statement at h
  cases d <;> simp_all [CE.isStmt]

theorem is_module_kind_ok {d : ce.Decl} (h : ce.is_module_kind d = ok true) :
    CE.assumed d = false ∧ CE.safe d = true := by
  unfold ce.is_module_kind at h
  cases d <;> first | (simp at h; done) | exact ⟨rfl, (is_safe_ok h).symm⟩

/-- `Ax`: the allowed axioms. -/
def allowedAxioms : List ce.Name :=
  [CE.top "propext", CE.dot (CE.top "Quot") "sound", CE.dot (CE.top "Classical") "choice"]

theorem allowed_ok {l : alloc.vec.Vec ce.Name} (h : ce.allowed_axioms = ok l) : l.val = allowedAxioms := by
  unfold ce.allowed_axioms at h; run at h
  obtain ⟨a, ha, o1, h1, b, hb, b', hb', o2, h2, c, hc, c', hc', h3⟩ := h
  rw [push_ok h3, push_ok h2, push_ok h1, top_ok (t := "propext") ha, dot_ok (t := "sound") hb',
    top_ok (t := "Quot") hb, dot_ok (t := "choice") hc', top_ok (t := "Classical") hc]
  simp [allowedAxioms]

/-- The names under `t`: `t`, and `t.x` for `x` in `l`. -/
def under (t : String) (l : List String) : List ce.Name := CE.top t :: l.map (CE.dot (CE.top t))

/-- The built-in names of nanoda (K3). -/
def builtinNames : List ce.Name :=
  under "eagerReduce" [] ++ under "Quot" ["mk", "lift", "ind"] ++ under "String" ["ofList"] ++
  under "Char" ["ofNat"] ++ under "List" ["nil", "cons"] ++ under "Bool" ["true", "false"] ++
  under "Nat" ["zero", "succ", "add", "sub", "mul", "pow", "mod", "div", "beq", "ble", "gcd",
    "xor", "land", "lor", "shiftLeft", "shiftRight"]

/-- One step of `builtin_names`: it adds the name `t`. -/
theorem top_step {s : Slice Std.U8} {t : String} {o l : alloc.vec.Vec ce.Name}
    {k : alloc.vec.Vec ce.Name → Result (alloc.vec.Vec ce.Name)}
    (h : (do let s ← lift s; let n ← ce.top s; let o ← alloc.vec.Vec.push o n; k o) = ok l)
    (ht : toBytes s.val = utf8 t := by decide +kernel) :
    ∃ o' : alloc.vec.Vec ce.Name, o'.val = o.val ++ [CE.top t] ∧ k o' = ok l := by
  run at h
  obtain ⟨n, hn, o', ho, h⟩ := h
  exact ⟨o', by rw [push_ok ho, top_ok hn ht], h⟩

/-- The same, for the name `t.x`. -/
theorem dot_step {s s' : Slice Std.U8} {t x : String} {o l : alloc.vec.Vec ce.Name}
    {k : alloc.vec.Vec ce.Name → Result (alloc.vec.Vec ce.Name)}
    (h : (do
      let s ← lift s; let n ← ce.top s; let s ← lift s'; let n ← ce.dot n s
      let o ← alloc.vec.Vec.push o n; k o) = ok l)
    (ht : toBytes s.val = utf8 t := by decide +kernel)
    (hx : toBytes s'.val = utf8 x := by decide +kernel) :
    ∃ o' : alloc.vec.Vec ce.Name, o'.val = o.val ++ [CE.dot (CE.top t) x] ∧ k o' = ok l := by
  run at h
  obtain ⟨n, hn, m, hm, o', ho, h⟩ := h
  exact ⟨o', by rw [push_ok ho, dot_ok hm hx, top_ok hn ht], h⟩

theorem builtin_ok {l : alloc.vec.Vec ce.Name} (h : ce.builtin_names = ok l) :
    l.val = builtinNames := by
  unfold ce.builtin_names at h
  obtain ⟨_, h0, h⟩ := top_step (t := "eagerReduce") h
  obtain ⟨_, h1, h⟩ := top_step (t := "Quot") h
  obtain ⟨_, h2, h⟩ := dot_step (t := "Quot") (x := "mk") h
  obtain ⟨_, h3, h⟩ := dot_step (t := "Quot") (x := "lift") h
  obtain ⟨_, h4, h⟩ := dot_step (t := "Quot") (x := "ind") h
  obtain ⟨_, h5, h⟩ := top_step (t := "String") h
  obtain ⟨_, h6, h⟩ := dot_step (t := "String") (x := "ofList") h
  obtain ⟨_, h7, h⟩ := top_step (t := "Char") h
  obtain ⟨_, h8, h⟩ := dot_step (t := "Char") (x := "ofNat") h
  obtain ⟨_, h9, h⟩ := top_step (t := "List") h
  obtain ⟨_, h10, h⟩ := dot_step (t := "List") (x := "nil") h
  obtain ⟨_, h11, h⟩ := dot_step (t := "List") (x := "cons") h
  obtain ⟨_, h12, h⟩ := top_step (t := "Bool") h
  obtain ⟨_, h13, h⟩ := dot_step (t := "Bool") (x := "true") h
  obtain ⟨_, h14, h⟩ := dot_step (t := "Bool") (x := "false") h
  obtain ⟨_, h15, h⟩ := top_step (t := "Nat") h
  obtain ⟨_, h16, h⟩ := dot_step (t := "Nat") (x := "zero") h
  obtain ⟨_, h17, h⟩ := dot_step (t := "Nat") (x := "succ") h
  obtain ⟨_, h18, h⟩ := dot_step (t := "Nat") (x := "add") h
  obtain ⟨_, h19, h⟩ := dot_step (t := "Nat") (x := "sub") h
  obtain ⟨_, h20, h⟩ := dot_step (t := "Nat") (x := "mul") h
  obtain ⟨_, h21, h⟩ := dot_step (t := "Nat") (x := "pow") h
  obtain ⟨_, h22, h⟩ := dot_step (t := "Nat") (x := "mod") h
  obtain ⟨_, h23, h⟩ := dot_step (t := "Nat") (x := "div") h
  obtain ⟨_, h24, h⟩ := dot_step (t := "Nat") (x := "beq") h
  obtain ⟨_, h25, h⟩ := dot_step (t := "Nat") (x := "ble") h
  obtain ⟨_, h26, h⟩ := dot_step (t := "Nat") (x := "gcd") h
  obtain ⟨_, h27, h⟩ := dot_step (t := "Nat") (x := "xor") h
  obtain ⟨_, h28, h⟩ := dot_step (t := "Nat") (x := "land") h
  obtain ⟨_, h29, h⟩ := dot_step (t := "Nat") (x := "lor") h
  obtain ⟨_, h30, h⟩ := dot_step (t := "Nat") (x := "shiftLeft") h
  run at h
  obtain ⟨a, ha, b, hb, h⟩ := h
  rw [push_ok h, dot_ok (t := "shiftRight") hb, top_ok (t := "Nat") ha, h30, h29, h28, h27, h26, h25, h24, h23, h22, h21, h20, h19, h18, h17, h16, h15, h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1, h0]
  simp [builtinNames, under]

end MarginCore
