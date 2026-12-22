/-
# Proofs: what each check of the guest says

For each check of `core/src/guest.rs`, what it says of the journal and the input if it
passes: `Passed`, in terms of lists. `Proofs/Guest.lean` proves layer 2's checks from it.
-/
module

public import MarginCore.Proofs.Tree

@[expose] public section

namespace MarginCore

open Aeneas Aeneas.Std Result ControlFlow
open margin_core MarginModel
open MarginModel.Formats (DeclForm)

variable {N E T S D K M : Type} [DeclForm N E T] {H : host.Host S N T D K M}
  {W : Ideal N E T D K M}

/-- An item whose names and references are those of its declaration, an entry. -/
structure IsRead (y : data.Item N T) : Prop where
  entry : DeclForm.entry y.decl = y.decl
  names : y.names.val = DeclForm.names y.decl
  key : y.names.val = DeclForm.key y.decl :: y.names.val.tail
  refs : ∀ n, n ∈ y.refs.val ↔ n ∈ DeclForm.refs y.decl

theorem is_read_ok (C : Correct H W) {y : data.Item N T} (h : guest.is_read H y = ok true) :
    IsRead y := by
  unfold guest.is_read at h
  steps at h
  obtain ⟨h1, h2, ns, hns, h3, rs, hrs, h4⟩ := h
  have hn := same_ok C h3
  have hr := same_ok C h4
  simp only [deref_val] at hn hr
  have hn : y.names.val = DeclForm.names y.decl := by rw [← hn, C.names hns]
  refine ⟨(C.is_entry h1).symm, hn, ?_, fun n ↦ by rw [← hr]; exact C.refs hrs n⟩
  rcases DeclForm.names_key y.decl with h | h
  · have h2 : 0 < y.names.val.length := by scalar_tac
    simp [hn, h] at h2
  · rw [hn]; exact h

theorem env_len_ok {inp : data.Input N T D K M} {n : Usize} (h : guest.env_len H inp = ok n) :
    n.val = inp.env_proofs.val.length := by
  unfold guest.env_len at h; simp at h; subst h; simp

theorem add_ok {a b c : Usize} (h : (a + b : Result Usize) = ok c) : c.val = a.val + b.val := by
  have := UScalar.add_equiv a b
  rw [h] at this; simp at this; exact this.2.1

theorem sub_ok {a b c : Usize} (h : (a - b : Result Usize) = ok c) : a.val = c.val + b.val := by
  have := UScalar.sub_equiv a b
  rw [h] at this; simp at this; omega

theorem mem_take {α : Type} {l : List α} {i k : ℕ} {a : α} (hi : i < k) (h : l[i]? = some a) :
    a ∈ l.take k :=
  List.mem_of_getElem? (i := i) (by rw [List.getElem?_take_of_lt hi, h])

theorem context_len_ok {inp : data.Input N T D K M} {n : Usize}
    (h : guest.context_len H inp = ok n) :
    n.val = inp.env_proofs.val.length + inp.opened.val.length := by
  unfold guest.context_len at h
  simpa using add_ok h

section

variable {j : data.Journal D K M} {inp : data.Input N T D K M}

theorem shape_ok (h : guest.shape H inp = ok true) :
    inp.items.val.length = inp.env_proofs.val.length + inp.opened.val.length + inp.own.val.length ∧
    ∀ p ∈ inp.iface.val, inp.env_proofs.val.length ≤ p.val := by
  unfold guest.shape at h
  steps at h
  obtain ⟨c, hc, n, hn, h1, h2⟩ := h
  refine ⟨?_, fun p hp ↦ ?_⟩
  · have h1 := congrArg UScalar.val h1
    simpa [add_ok hn, context_len_ok hc] using h1
  · have h : (do let i ← guest.env_len H inp; ok (decide (p ≥ i))) = ok true := all_ok.1 h2 p (by simpa using hp)
    steps at h
    obtain ⟨n, hn, h⟩ := h
    rw [← env_len_ok hn]; simpa using h

theorem env_root_ok (C : Correct H W) (h : guest.env_root H j inp = ok true) :
    W.envRoot (W.digest inp.env.decls) inp.env.decl_count.val (W.digest inp.env.names)
      inp.env.name_count.val = W.digest j.env := by
  unfold guest.env_root at h
  steps at h
  obtain ⟨d, hd, h⟩ := h
  rw [← C.hash_env_root hd, (C.digest_eq h).1 rfl]

/-- An environment item `y`, with its proof `p`: it is safe, its key and references are
its declaration's, and its leaf is on the declaration tree's root. -/
structure EnvItemOK (H : host.Host S N T D K M) (W : Ideal N E T D K M) (inp : data.Input N T D K M)
    (y : data.Item N T) (p : data.EnvProof D) : Prop where
  safe : DeclForm.safe y.decl = true
  key : y.names.val = DeclForm.key y.decl :: y.names.val.tail
  refs : ∀ n, n ∈ y.refs.val ↔ n ∈ DeclForm.refs y.decl
  stmt : p.full ≠ none → DeclForm.isStmt y.decl = true
  leaf : ∃ leaf, tree.on_root H inp.env.decls inp.env.decl_count leaf p.path = ok true ∧
    (p.full = none → W.digest leaf = W.envDecl (DeclForm.header y.decl) (W.declHash y.decl)
      y.axioms.val y.names.val) ∧
    ∀ f, p.full = some f → W.digest leaf = W.envDecl y.decl (W.digest f) y.axioms.val y.names.val

/-- An index below a vector's length, as a `usize`. -/
def idx (n : ℕ) (h : n ≤ Usize.max) : Usize := Usize.ofNatCore n (by scalar_tac)

@[simp] theorem idx_val {n : ℕ} (h : n ≤ Usize.max) : (idx n h).val = n := by simp [idx]

theorem lt_max {α : Type} {l : alloc.vec.Vec α} {k : ℕ} {a : α} (h : l.val[k]? = some a) :
    k < l.val.length ∧ k ≤ Usize.max :=
  ⟨(List.getElem?_eq_some_iff.1 h).1, by
    have := (List.getElem?_eq_some_iff.1 h).1; have := l.property; omega⟩

theorem env_opened_ok (C : Correct H W) (h : guest.env_opened H inp = ok true) (k : ℕ)
    (y : data.Item N T) (p : data.EnvProof D) (hy : inp.items.val[k]? = some y)
    (hp : inp.env_proofs.val[k]? = some p) : EnvItemOK H W inp y p := by
  unfold guest.env_opened at h
  steps at h
  obtain ⟨n, hn, h⟩ := h
  have h := all_below_ok.1 h (idx k (lt_max hp).2) (by rw [env_len_ok hn]; simpa using (lt_max hp).1)
  dsimp only [guest.env_opened.closure.Insts.CoreOpsFunctionFnTupleUsizeBool.call,
    guest.env_opened.closure.Insts.CoreOpsFunctionFnTupleUsizeBool] at h
  steps at h
  obtain ⟨y', hy', p', hp', h⟩ := h
  simp only [idx_val, hy, hp, Option.some.injEq] at hy' hp'
  subst hy' hp'
  have key : ∀ {k' n' : N} {l : alloc.vec.Vec N}, H.key y.decl = ok k' → l.val[(0#usize).val]? = some n' →
      H.name_eq k' n' = ok true → l.val = DeclForm.key y.decl :: l.val.tail := by
    intro k' n' l hk hn he
    rw [← C.key hk, (C.name_eq he).1 rfl]
    cases hl : l.val with
    | nil => simp [hl] at hn
    | cons a t => simp [hl] at hn; simp [hn]
  split at h
  · next hf =>
    steps at h
    obtain ⟨leaf, hl, hs, -, k', hk, n', hn', he, rs, hrs, hr, hroot⟩ := h
    have hr := same_ok C hr
    simp only [deref_val] at hr
    exact ⟨C.is_safe hs, key hk hn' he, fun n ↦ by rw [← hr]; exact C.refs hrs n,
      fun hne ↦ absurd hf hne, leaf, hroot, fun _ ↦ by simpa using C.hash_env_decl hl,
      fun f hf' ↦ by rw [hf] at hf'; cases hf'⟩
  · next f hf =>
    steps at h
    obtain ⟨hst, leaf, hl, hs, -, k', hk, n', hn', he, rs, hrs, hr, hroot⟩ := h
    have hr := same_ok C hr
    simp only [deref_val] at hr
    exact ⟨C.is_safe hs, key hk hn' he, fun n ↦ by rw [← hr]; exact C.refs hrs n,
      fun _ ↦ C.is_statement hst, leaf, hroot, fun hf' ↦ (by simp [hf] at hf'),
      fun f' hf' ↦ (by rw [hf] at hf'; cases hf'; simpa using C.hash_env_statement hl)⟩

theorem env_closed_ok (C : Correct H W) (h : guest.env_closed H inp = ok true) (k : ℕ)
    (y : data.Item N T) (hk : k < inp.env_proofs.val.length) (hy : inp.items.val[k]? = some y) :
    ∀ n ∈ y.refs.val, n ∈ y.names.val ∨ ∃ z ∈ inp.items.val.take k, n ∈ z.names.val := by
  call at h
  obtain ⟨n, hn, h⟩ := h
  have hm := (lt_max hy).2
  have h := all_below_ok.1 h (idx k hm) (by rw [env_len_ok hn]; simpa using hk)
  call at h
  obtain ⟨y', hy', h⟩ := h
  rw [idx_val, hy, Option.some.injEq] at hy'
  subst hy'
  intro m hmem
  have h := all_ok.1 h m (by simpa using hmem)
  call at h
  obtain ⟨b, hb, h⟩ := h
  obtain ⟨i, z, -, hi, hz, hn⟩ := defined_ok C h
  rw [add_ok hb, idx_val] at hi
  rcases Nat.lt_or_ge i k with hlt | hge
  · exact .inr ⟨z, mem_take (i := i) (hlt) hz, hn⟩
  · obtain rfl : i = k := by simp at hi; omega
    rw [hy, Option.some.injEq] at hz
    exact .inl (hz ▸ hn)

theorem dep_receipts_ok {h₀ : S} (h : guest.dep_receipts H h₀ inp = ok true) :
    ∀ d ∈ inp.deps.val, H.receipt h₀ d = ok true := by
  unfold guest.dep_receipts at h
  exact fun d hd ↦ all_ok.1 h d (by simpa using hd)

theorem deps_same_image_ok (C : Correct H W) (h : guest.deps_same_image H j inp = ok true) :
    ∀ d ∈ inp.deps.val, d.self_id = j.self_id := by
  unfold guest.deps_same_image at h
  exact fun d hd ↦ (C.digest_eq (all_ok.1 h d (by simpa using hd))).1 rfl

theorem deps_same_env_ok (C : Correct H W) (h : guest.deps_same_env H j inp = ok true) :
    ∀ d ∈ inp.deps.val, d.env = j.env := by
  unfold guest.deps_same_env at h
  exact fun d hd ↦ (C.digest_eq (all_ok.1 h d (by simpa using hd))).1 rfl

theorem deps_private_ok (h : guest.deps_private H inp = ok true) :
    ∀ d ∈ inp.deps.val, d.is_public = false := by
  unfold guest.deps_private at h
  intro d hd
  have h := all_ok.1 h d (by simpa using hd)
  call at h
  simpa using h

/-- The opened item `y`, with sources `l`: it is read, it has a source, and its leaf is
on the interface root of each of its dependencies. -/
structure OpenedOK (H : host.Host S N T D K M) (W : Ideal N E T D K M) (inp : data.Input N T D K M)
    (y : data.Item N T) (l : List (data.Source D)) : Prop where
  read : IsRead y
  sources : l ≠ []
  leaf : ∀ s ∈ l, ∃ d leaf, inp.deps.val[s.dep.val]? = some d ∧
    tree.on_root H d.iface d.size leaf s.path = ok true ∧
    W.digest leaf = W.tree.leaf (.priv (W.digest s.salt) (entryOf y.decl y.axioms.val))

theorem opened_on_root_ok (C : Correct H W) (h : guest.opened_on_root H inp = ok true) (k : ℕ)
    (y : data.Item N T) (l : alloc.vec.Vec (data.Source D))
    (hy : inp.items.val[inp.env_proofs.val.length + k]? = some y) (hl : inp.opened.val[k]? = some l) :
    OpenedOK H W inp y l.val := by
  call at h
  have h := all_below_ok.1 h (idx k (lt_max hl).2) (by simpa using (lt_max hl).1)
  call at h
  obtain ⟨n, hn, m, hm, y', hy', hr, l', hl', hne, h⟩ := h
  rw [add_ok hm, env_len_ok hn, idx_val, hy, Option.some.injEq] at hy'
  rw [idx_val, hl, Option.some.injEq] at hl'
  subst hy' hl'
  have hr := is_read_ok C hr
  refine ⟨hr, fun h0 ↦ by simp [h0] at hne, fun s hs ↦ ?_⟩
  have h := all_ok.1 h s (by simpa using hs)
  call at h
  obtain ⟨d, hd, leaf, hleaf, h⟩ := h
  exact ⟨d, leaf, hd, h, by simpa using C.hash_private_leaf hleaf hr.entry⟩

theorem is_source_ok {dep : Usize} {l : Slice (data.Source D)}
    (h : guest.is_source H dep l = ok true) : ∃ s ∈ l.val, s.dep = dep := by
  call at h
  obtain ⟨s, hs, h⟩ := any_true h
  call at h
  exact ⟨s, hs, by simpa using h⟩

theorem opened_closed_ok (C : Correct H W) (h : guest.opened_closed H inp = ok true) (k : ℕ)
    (y : data.Item N T) (l : alloc.vec.Vec (data.Source D))
    (hy : inp.items.val[inp.env_proofs.val.length + k]? = some y) (hl : inp.opened.val[k]? = some l) :
    ∀ n ∈ y.refs.val, (∃ z ∈ inp.items.val.take inp.env_proofs.val.length, n ∈ z.names.val) ∨
      n ∈ y.names.val ∨ ∀ s ∈ l.val, ∃ k' < k, ∃ z l',
        inp.items.val[inp.env_proofs.val.length + k']? = some z ∧ inp.opened.val[k']? = some l' ∧
        n ∈ z.names.val ∧ ∃ s' ∈ l'.val, s'.dep = s.dep := by
  call at h
  have h := all_below_ok.1 h (idx k (lt_max hl).2) (by simpa using (lt_max hl).1)
  call at h
  obtain ⟨n, hn, m, hm, y', hy', h⟩ := h
  rw [add_ok hm, env_len_ok hn, idx_val, hy, Option.some.injEq] at hy'
  subst hy'
  intro x hx
  have h := all_ok.1 h x (by simpa using hx)
  have h : guest.opened_ref H inp (idx k (lt_max hl).2) x = ok true := h
  unfold guest.opened_ref at h
  obtain ⟨b, hb, h⟩ := bind_eq_ok.1 h
  have hb := env_len_ok hb
  obtain ⟨i, _, z, hz, hxz, h⟩ := found_ok C h
  have h : (if i < b then ok true else _) = ok true := h
  split at h
  · next hi => exact .inl ⟨z, mem_take (i := i.val) (by scalar_tac) hz, hxz⟩
  · next hi =>
    obtain ⟨c, hc, h⟩ := bind_eq_ok.1 h
    have hc := sub_ok hc
    have hic : i.val = inp.env_proofs.val.length + c.val := by scalar_tac
    rw [hic] at hz
    right
    split at h
    · next he =>
      rw [he, idx_val, hy, Option.some.injEq] at hz
      exact .inl (hz ▸ hxz)
    · split at h
      · next hlt =>
        right
        steps at h
        obtain ⟨l', hl', h⟩ := h
        rw [idx_val, hl, Option.some.injEq] at hl'
        subst hl'
        intro s' hs'
        have h := all_ok.1 h s' (by simpa using hs')
        call at h
        obtain ⟨c', hc', l', hl', h⟩ := h
        obtain rfl : c' = c := usize_ext (by have := sub_ok hc'; omega)
        obtain ⟨s'', hs'', he⟩ := is_source_ok h
        exact ⟨c'.val, by simpa using UScalar.lt_equiv _ _ |>.1 hlt,
          z, l', hz, hl', hxz, s'', by simpa using hs'', he⟩
      · simp at h

theorem deps_used_ok (h : guest.deps_used H inp = ok true) (k : ℕ) (d : data.Journal D K M)
    (hd : inp.deps.val[k]? = some d) : ∃ l ∈ inp.opened.val, ∃ s ∈ l.val, s.dep.val = k := by
  call at h
  have h := all_below_ok.1 h (idx k (lt_max hd).2) (by simpa using (lt_max hd).1)
  call at h
  obtain ⟨l, hl, h⟩ := any_true h
  call at h
  obtain ⟨s, hs, he⟩ := is_source_ok h
  exact ⟨l, by simpa using hl, s, by simpa using hs, by rw [he]; simp⟩

/-- The module's item `y`, for declaration `w`: it is read, it is `w`'s entry, and `w`'s
references are its own. -/
structure OwnOK (y : data.Item N T) (w : data.Own N T D) : Prop where
  read : IsRead y
  entry : y.decl = DeclForm.entry w.full
  refs : ∀ n, n ∈ w.refs.val ↔ n ∈ DeclForm.refs w.full

theorem own_entries_ok (C : Correct H W) (h : guest.own_entries H inp = ok true) (k : ℕ)
    (y : data.Item N T) (w : data.Own N T D)
    (hy : inp.items.val[inp.env_proofs.val.length + inp.opened.val.length + k]? = some y)
    (hw : inp.own.val[k]? = some w) : OwnOK y w := by
  call at h
  have h := all_below_ok.1 h (idx k (lt_max hw).2) (by simpa using (lt_max hw).1)
  call at h
  obtain ⟨n, hn, m, hm, y', hy', hr, w', hw', he, rs, hrs, h⟩ := h
  rw [add_ok hm, context_len_ok hn, idx_val, hy, Option.some.injEq] at hy'
  rw [idx_val, hw, Option.some.injEq] at hw'
  subst hy' hw'
  have h := same_ok C h
  simp only [deref_val] at h
  exact ⟨is_read_ok C hr, C.is_entry he, fun n ↦ by rw [← h]; exact C.refs hrs n⟩

theorem fresh_ok (h : guest.fresh H inp = ok true) (k : ℕ)
    (y : data.Item N T) (w : data.Own N T D)
    (hy : inp.items.val[inp.env_proofs.val.length + inp.opened.val.length + k]? = some y)
    (hw : inp.own.val[k]? = some w) :
    ∀ n ∈ y.names.val, ∃ d p, H.hash_name n = ok d ∧ tree.is_absent H inp.env d p = ok true := by
  call at h
  have h := all_below_ok.1 h (idx k (lt_max hw).2) (by simpa using (lt_max hw).1)
  call at h
  obtain ⟨n, hn, m, hm, y', hy', w', hw', -, h⟩ := h
  rw [add_ok hm, context_len_ok hn, idx_val, hy, Option.some.injEq] at hy'
  subst hy'
  intro x hx
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hx
  have h := all_below_ok.1 h (idx i (lt_max hi).2) (by simpa using (lt_max hi).1)
  call at h
  obtain ⟨x', hx', d, hd, p, -, h⟩ := h
  rw [idx_val, hi, Option.some.injEq] at hx'
  subst hx'
  exact ⟨d, p, hd, h⟩

theorem not_reserved_ok (C : Correct H W) (h : guest.not_reserved H inp = ok true) :
    ∀ y ∈ inp.items.val.drop (inp.env_proofs.val.length + inp.opened.val.length),
      ∀ n ∈ y.names.val, ∀ d ∈ W.builtins, n ∉ d.names := by
  call at h
  obtain ⟨b, hb, n, hn, s, ⟨-, hs⟩, h⟩ := h
  rw [context_len_ok hn] at hs
  intro y hy x hx d hd hxd
  have h := all_ok.1 h y (by rw [hs]; exact hy)
  call at h
  have h := all_ok.1 h x (by simpa using hx)
  call at h
  simp at h
  exact absurd ((mem_ok C h).2 (by simpa using C.builtin_names hb d hd x hxd)) (by simp)

theorem names_unique_ok (h : guest.names_unique H inp = ok true) :
    (inp.items.val.flatMap (·.names.val)).Nodup := by
  call at h
  have key : ∀ i y k n, inp.items.val[i]? = some y → y.names.val[k]? = some n →
      ∃ p q : Usize, guest.find H inp n = ok (some (p, q)) ∧ p.val = i ∧ q.val = k := by
    intro i y k n hy hn
    have h := all_below_ok.1 h (idx i (lt_max hy).2) (by simpa using (lt_max hy).1)
    call at h
    obtain ⟨y', hy', h⟩ := h
    rw [idx_val, hy, Option.some.injEq] at hy'
    subst hy'
    have h := all_below_ok.1 h (idx k (lt_max hn).2) (by simpa using (lt_max hn).1)
    call at h
    obtain ⟨y', hy', n', hn', o, ho, h⟩ := h
    rw [idx_val, hy, Option.some.injEq] at hy'
    subst hy'
    rw [idx_val, hn, Option.some.injEq] at hn'
    subst hn'
    rcases o with _ | ⟨p, q⟩
    · simp at h
    · have h : (if p = idx i _ then ok (decide (q = idx k _)) else ok false) = ok true := h
      rw [ite_ok] at h
      exact ⟨p, q, ho, by simp [h.1], by simp [show q = idx k _ by simpa using h.2]⟩
  -- Two places of one name are both the place that `find` gives.
  have same : ∀ {i i' : ℕ} {y y' : data.Item N T} {k k' : ℕ} {n : N}, inp.items.val[i]? = some y → inp.items.val[i']? = some y' →
      y.names.val[k]? = some n → y'.names.val[k']? = some n → i = i' ∧ k = k' := by
    intro i i' y y' k k' n hy hy' hn hn'
    obtain ⟨p, q, h1, rfl, rfl⟩ := key i y k n hy hn
    obtain ⟨p', q', h2, rfl, rfl⟩ := key i' y' k' n hy' hn'
    rw [h1] at h2; simp at h2; simp [h2]
  rw [List.nodup_flatMap]
  refine ⟨fun y hy ↦ ?_, List.pairwise_iff_getElem.2 fun i i' hi hi' hlt n hn hn' ↦ ?_⟩
  · obtain ⟨i, hi⟩ := List.getElem?_of_mem hy
    refine List.pairwise_iff_getElem.2 fun k k' hk hk' hlt he ↦ ?_
    have := (same hi hi (List.getElem?_eq_getElem hk) (he ▸ List.getElem?_eq_getElem hk')).2
    omega
  · obtain ⟨k, hk⟩ := List.getElem?_of_mem hn
    obtain ⟨k', hk'⟩ := List.getElem?_of_mem hn'
    have := (same (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hi') hk hk').1
    omega

theorem user_kinds_ok (C : Correct H W) (h : guest.user_kinds H inp = ok true) :
    ∀ w ∈ inp.own.val, DeclForm.assumed w.full = false ∧ DeclForm.safe w.full = true := by
  call at h
  intro w hw
  have h := all_ok.1 h w (by simpa using hw)
  exact C.is_module_kind h

theorem kernels_accept_ok (h : guest.kernels_accept H j inp = ok true) :
    ∀ k ∈ j.kernels.val, ∃ c : Slice (data.Item N T),
      c.val = inp.items.val.take (inp.env_proofs.val.length + inp.opened.val.length) ∧
      H.kernel_accepts k c inp.own.deref = ok true := by
  call at h
  intro k hk
  have h := all_ok.1 h k (by simpa using hk)
  call at h
  obtain ⟨n, hn, c, ⟨-, hc⟩, h⟩ := h
  exact ⟨c, by rw [hc, context_len_ok hn], h⟩

theorem kernels_ok (C : Correct H W) (h : guest.kernels H j inp = ok true) :
    ∀ k ∈ j.kernels.val, ∀ d ∈ inp.deps.val, k ∈ d.kernels.val := by
  call at h
  intro k hk d hd
  have h := all_ok.1 h k (by simpa using hk)
  call at h
  have h := all_ok.1 h d (by simpa using hd)
  call at h
  simpa using has_kernel_ok C (show list.has_kernel H k d.kernels.deref = ok true from h)

theorem axioms_ok_ok (C : Correct H W) (h : guest.axioms_ok H inp = ok true) (k : ℕ)
    (y : data.Item N T) (w : data.Own N T D)
    (hy : inp.items.val[inp.env_proofs.val.length + inp.opened.val.length + k]? = some y)
    (hw : inp.own.val[k]? = some w) :
    let before := inp.items.val.take (inp.env_proofs.val.length + inp.opened.val.length + k)
    (∀ a ∈ y.axioms.val, a ∈ W.Ax) ∧
    (∀ n ∈ w.refs.val, ∃ z ∈ before, n ∈ z.names.val ∧ ∀ a ∈ z.axioms.val, a ∈ y.axioms.val) ∧
    ∀ a ∈ y.axioms.val, ∃ z ∈ before, a ∈ z.axioms.val ∧ ∃ n ∈ w.refs.val, n ∈ z.names.val := by
  call at h
  obtain ⟨ax, hax, h⟩ := h
  have h := all_below_ok.1 h (idx k (lt_max hw).2) (by simpa using (lt_max hw).1)
  call at h
  obtain ⟨n, hn, m, hm, y', hy', w', hw', h1, h2, h3⟩ := h
  have hmv : m.val = inp.env_proofs.val.length + inp.opened.val.length + k := by
    rw [add_ok hm, context_len_ok hn, idx_val]
  rw [hmv] at hy'
  rw [hy, Option.some.injEq] at hy'
  rw [idx_val, hw, Option.some.injEq] at hw'
  subst hy' hw'
  refine ⟨fun a ha ↦ ?_, fun x hx ↦ ?_, fun a ha ↦ ?_⟩
  · rw [← C.allowed_axioms hax]
    simpa using subset_ok C h1 a (by simpa using ha)
  · have h := all_ok.1 h2 x (by simpa using hx)
    call at h
    obtain ⟨i, _, z, hz, hxz, h⟩ := found_ok C (show guest.axioms_cover H inp m x _ = ok true from h)
    have h : (if i < m then _ else ok false) = ok true := h
    steps at h
    obtain ⟨hi, z', hz', h⟩ := h
    rw [hz, Option.some.injEq] at hz'
    subst hz'
    exact ⟨z, mem_take (i := i.val) (by scalar_tac) hz, hxz, fun a ha ↦ by
      simpa using subset_ok C h a (by simpa using ha)⟩
  · have h := all_ok.1 h3 a (by simpa using ha)
    call at h
    obtain ⟨x, hx, h⟩ := any_true h
    call at h
    obtain ⟨i, _, z, hz, hxz, h⟩ := found_ok C (show guest.has_axiom H inp m x a = ok true from h)
    have h : (if i < m then _ else ok false) = ok true := h
    steps at h
    obtain ⟨hi, z', hz', h⟩ := h
    rw [hz, Option.some.injEq] at hz'
    subst hz'
    exact ⟨z, mem_take (i := i.val) (by scalar_tac) hz,
      by simpa using (mem_ok C h).1 rfl, x, by simpa using hx, hxz⟩

theorem in_iface_ok (C : Correct H W) {n : N} (h : guest.in_iface H inp n = ok true) :
    ∃ p ∈ inp.iface.val, ∃ z, inp.items.val[p.val]? = some z ∧ n ∈ z.names.val := by
  obtain ⟨i, _, z, hz, hn, h⟩ := found_ok C h
  obtain ⟨p, hp, h⟩ := any_true h
  call at h
  obtain rfl : p = i := by simpa using h
  exact ⟨p, by simpa using hp, z, hz, hn⟩

theorem exports_in_ok (C : Correct H W) (h : guest.exports_in H inp = ok true) :
    ∀ n ∈ inp.exports.val,
      (∃ y ∈ inp.items.val.drop (inp.env_proofs.val.length + inp.opened.val.length), n ∈ y.names.val) ∧
      ∃ p ∈ inp.iface.val, ∃ z, inp.items.val[p.val]? = some z ∧ n ∈ z.names.val := by
  call at h
  intro n hn
  have h := all_ok.1 h n (by simpa using hn)
  call at h
  obtain ⟨m, hm, h1, h2⟩ := h
  obtain ⟨i, z, hi, -, hz, hnz⟩ := defined_ok C h1
  rw [context_len_ok hm] at hi
  refine ⟨⟨z, List.mem_of_getElem? (i := i - (inp.env_proofs.val.length + inp.opened.val.length)) ?_, hnz⟩, in_iface_ok C h2⟩
  rw [List.getElem?_drop, Nat.add_sub_cancel' hi, hz]

/-- Each position in `cone` is of an item that defines an export, or a name that an item
at an earlier position mentions; and every item of the interface has a position. -/
theorem iface_cone_ok (C : Correct H W) (h : guest.iface_cone H inp = ok true) :
    (∀ k (i : Usize), inp.cone.val[k]? = some i → ∃ p z, inp.iface.val[i.val]? = some p ∧
      inp.items.val[p.val]? = some z ∧ ∃ n ∈ z.names.val, n ∈ inp.exports.val ∨
        ∃ b ∈ inp.cone.val.take k, ∃ p' z', inp.iface.val[b.val]? = some p' ∧
          inp.items.val[p'.val]? = some z' ∧ n ∈ z'.refs.val) ∧
    ∀ i < inp.iface.val.length, ∃ c ∈ inp.cone.val, c.val = i := by
  call at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun k i hi ↦ ?_, fun i hi ↦ ?_⟩
  · obtain ⟨b, hb, h⟩ := all_prefix_ok h1 k i (by simpa using hi)
    call at h
    obtain ⟨p, hp, z, hz, h⟩ := h
    obtain ⟨n, hn, h⟩ := any_true h
    call at h
    refine ⟨p, z, hp, hz, n, by simpa using hn, ?_⟩
    rcases h with ⟨-, h⟩ | h
    · right
      obtain ⟨c, hc, h⟩ := any_true h
      call at h
      obtain ⟨p', hp', z', hz', h⟩ := h
      exact ⟨c, by simpa [hb] using hc, p', z', hp', hz', by simpa using (mem_ok C h).1 rfl⟩
    · exact .inl (by simpa using (mem_ok C h).1 rfl)
  · have hm : i ≤ Usize.max := by have := inp.iface.property; omega
    have h := all_below_ok.1 h2 (idx i hm) (by simpa using hi)
    call at h
    obtain ⟨c, hc, h⟩ := any_true h
    call at h
    exact ⟨c, by simpa using hc, by rw [show c = idx i hm by simpa using h, idx_val]⟩

theorem cone_closed_ok (C : Correct H W) (h : guest.cone_closed H inp = ok true) :
    ∀ p ∈ inp.iface.val, ∃ z, inp.items.val[p.val]? = some z ∧ ∀ n ∈ z.refs.val,
      (∃ p ∈ inp.iface.val, ∃ z, inp.items.val[p.val]? = some z ∧ n ∈ z.names.val) ∨
      ∃ y ∈ inp.items.val.take inp.env_proofs.val.length, n ∈ y.names.val := by
  call at h
  intro p hp
  have h := all_ok.1 h p (by simpa using hp)
  call at h
  obtain ⟨z, hz, h⟩ := h
  refine ⟨z, hz, fun n hn ↦ ?_⟩
  have h := all_ok.1 h n (by simpa using hn)
  call at h
  obtain ⟨m, hm, h⟩ := h
  rcases h with ⟨-, h⟩ | h
  · exact .inl (in_iface_ok C h)
  · obtain ⟨i, z, -, hi, hz, hnz⟩ := defined_ok C h
    rw [env_len_ok hm] at hi
    exact .inr ⟨z, mem_take (i := i) (hi) hz, hnz⟩

/-- `commits`: the journal's root and size are those of the leaves. -/
theorem commits_ok (C : Correct H W) {l o : Slice D} (h : guest.commits H j l o = ok true) :
    j.size.val = l.val.length ∧ W.digest j.iface = treeRoot W (l.val.map W.digest) := by
  call at h
  obtain ⟨h1, -, r, hr, h⟩ := h
  refine ⟨by rw [h1]; simp, ?_⟩
  rw [← (C.digest_eq h).1 rfl]; exact root_ok C hr

theorem filterMap_get {α : Type} {f : Usize → Option α} : ∀ (l : List Usize),
    (∀ p ∈ l, ∃ z, f p = some z) → ∀ i : ℕ, (l.filterMap f)[i]? = l[i]?.bind f
  | [], _, i => by simp
  | a :: l, hl, i => by
    obtain ⟨z, hz⟩ := hl a (by simp)
    rw [List.filterMap_cons_some hz]
    cases i with
    | zero => simp [hz]
    | succ i => simpa using filterMap_get l (fun p hp ↦ hl p (by simp [hp])) i

/-- `map` over positions of the interface, as a list. -/
theorem map_items {F : Type} {I : core.ops.function.Fn F (Usize × Usize) D} {f : F}
    {v : alloc.vec.Vec D} {g : ℕ → data.Item N T → Hash} (h : list.map I inp.iface.deref f = ok v)
    (hf : ∀ i, ∀ p ∈ inp.iface.val, ∀ d, I.call f (i, p) = ok d → ∃ z, inp.items.val[p.val]? = some z ∧ W.digest d = g i.val z) :
    v.val.map W.digest = (inp.iface.val.filterMap fun p ↦ inp.items.val[p.val]?).mapIdx g ∧
      v.val.length = inp.iface.val.length ∧
      (∀ p ∈ inp.iface.val, ∃ z, inp.items.val[p.val]? = some z) := by
  obtain ⟨hl, h⟩ := map_ok.1 h
  simp only [deref_val] at hl h
  have hall : ∀ p ∈ inp.iface.val, ∃ z, inp.items.val[p.val]? = some z := by
    intro p hp
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hp
    obtain ⟨d, -, hd⟩ := h (idx i (lt_max hi).2) p (by simpa using hi)
    obtain ⟨z, hz, -⟩ := hf _ _ hp _ hd
    exact ⟨z, hz⟩
  refine ⟨?_, hl, hall⟩
  refine List.ext_getElem? fun i ↦ ?_
  rw [List.getElem?_map, List.getElem?_mapIdx, filterMap_get _ hall]
  cases hp : inp.iface.val[i]? with
  | none =>
    have : v.val[i]? = none := by rw [List.getElem?_eq_none_iff] at hp ⊢; omega
    simp [this]
  | some p =>
    obtain ⟨d, hd, hc⟩ := h (idx i (lt_max hp).2) p (by simpa using hp)
    obtain ⟨z, hz, hg⟩ := hf _ _ (List.mem_of_getElem? hp) _ hc
    simp only [idx_val] at hd hg
    simp [hd, hz, hg]

/-- The hash of an interface leaf. -/
noncomputable def leafOf (W : Ideal N E T D K M) (pub : Bool) (salt : D) (i : ℕ) (z : data.Item N T) :
    Leaf (syn N E T) :=
  if pub then .pub (entryOf z.decl z.axioms.val)
  else .priv (W.leafSalt (W.digest salt) i) (entryOf z.decl z.axioms.val)

theorem iface_ok (C : Correct H W) (h : guest.iface H j inp = ok true)
    (hentry : ∀ p ∈ inp.iface.val, ∀ z, inp.items.val[p.val]? = some z → DeclForm.entry z.decl = z.decl) :
    j.size.val = inp.iface.val.length ∧
    (∀ p ∈ inp.iface.val, ∃ z, inp.items.val[p.val]? = some z) ∧
    W.digest j.iface = (merkle W.tree).commit
      ((inp.iface.val.filterMap fun p ↦ inp.items.val[p.val]?).mapIdx
        (leafOf W j.is_public inp.salt)) := by
  have key : ∀ {l o : alloc.vec.Vec D}, guest.commits H j l.deref o.deref = ok true →
      ∀ {F : Type} {I : core.ops.function.Fn F (Usize × Usize) D} {f : F},
      list.map I inp.iface.deref f = ok l →
      (∀ i p d, I.call f (i, p) = ok d → ∃ z, inp.items.val[p.val]? = some z ∧
        (DeclForm.entry z.decl = z.decl →
          W.digest d = W.tree.leaf (leafOf W j.is_public inp.salt i.val z))) →
      j.size.val = inp.iface.val.length ∧
      (∀ p ∈ inp.iface.val, ∃ z, inp.items.val[p.val]? = some z) ∧
      W.digest j.iface = (merkle W.tree).commit
        ((inp.iface.val.filterMap fun p ↦ inp.items.val[p.val]?).mapIdx
          (leafOf W j.is_public inp.salt)) := by
    intro l o hc F I f hm hf
    obtain ⟨h1, h2, h3⟩ := map_items (W := W) (inp := inp)
      (g := fun i z ↦ W.tree.leaf (leafOf W j.is_public inp.salt i z)) hm fun i p hp d hd ↦ by
        obtain ⟨z, hz, h⟩ := hf i p d hd
        exact ⟨z, hz, h (hentry p hp z hz)⟩
    obtain ⟨hs, hr⟩ := commits_ok C hc
    refine ⟨by simpa [h2] using hs, h3, ?_⟩
    rw [hr, treeRoot_leaves, deref_val, h1]
    congr 1
    exact List.ext_getElem? fun i ↦ by simp [List.getElem?_mapIdx, Function.comp_def]
  call at h
  split at h
  · next hp =>
    steps at h
    obtain ⟨l, hl, o, -, h⟩ := h
    refine key h hl fun i p d hd ↦ ?_
    call at hd
    obtain ⟨z, hz, hd⟩ := hd
    call at hd
    exact ⟨z, hz, fun he ↦ by simpa [leafOf, hp] using C.hash_public_leaf hd he⟩
  · next hp =>
    steps at h
    obtain ⟨l, hl, o, -, h⟩ := h
    refine key h hl fun i p d hd ↦ ?_
    call at hd
    obtain ⟨z, hz, t, ht, hd⟩ := hd
    exact ⟨z, hz, fun he ↦ by simpa [leafOf, hp, C.hash_leaf_salt ht] using C.hash_private_leaf hd he⟩

theorem same_use_ok (C : Correct H W) {u v : data.Use D M} (h : guest.same_use H u v = ok true) :
    u = v := by
  call at h
  obtain ⟨h1, h2, h3⟩ := h
  have h1 := (C.digest_eq h1).1 rfl
  have h2 := (C.module_eq h2).1 rfl
  have h3 := (C.digest_eq h3).1 rfl
  cases u; cases v; simp_all

/-- A dependency, as an item of `uses`. -/
def depUse (d : data.Journal D K M) : data.Use D M := ⟨d.iface, d.module, d.owner⟩

theorem is_dep_ok (C : Correct H W) {u : data.Use D M} {d : data.Journal D K M}
    (h : guest.is_dep H u d = ok true) : u = depUse d := by
  call at h
  obtain ⟨h1, h2, h3⟩ := h
  have h1 := (C.digest_eq h1).1 rfl
  have h2 := (C.module_eq h2).1 rfl
  have h3 := (C.digest_eq h3).1 rfl
  cases u; simp_all [depUse]

theorem uses_ok (C : Correct H W) (h : guest.uses H j inp = ok true) :
    (j.uses.val.map W.use).Pairwise W.useLt ∧
    (∀ u ∈ j.uses.val, u.owner ≠ j.owner ∧ ∃ d ∈ inp.deps.val, u = depUse d ∨ u ∈ d.uses.val) ∧
    ∀ d ∈ inp.deps.val, (d.owner = j.owner ∨ depUse d ∈ j.uses.val) ∧
      ∀ u ∈ d.uses.val, u.owner = j.owner ∨ u ∈ j.uses.val := by
  call at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨?_, fun u hu ↦ ?_, fun d hd ↦ ⟨?_, ?_⟩⟩
  · rw [List.pairwise_map]
    refine List.pairwise_iff_getElem.2 fun i i' hi hi' hlt ↦ ?_
    obtain ⟨t, ht, h⟩ := all_prefix_ok h1 i' _ (List.getElem?_eq_getElem (by simpa using hi'))
    call at h
    have h := all_ok.1 h j.uses.val[i] (by
      rw [ht]; exact List.mem_take_iff_getElem.2 ⟨i, by simpa using ⟨hlt, hi⟩, by simp⟩)
    exact C.use_lt h
  · have h := all_ok.1 h2 u (by simpa using hu)
    call at h
    obtain ⟨ho, h⟩ := h
    refine ⟨fun he ↦ absurd ((C.digest_eq ho).2 he) (by simp), ?_⟩
    obtain ⟨d, hd, h⟩ := any_true h
    refine ⟨d, by simpa using hd, ?_⟩
    call at h
    call at h
    rcases h with ⟨-, h⟩ | h
    · obtain ⟨v, hv, h⟩ := any_true h
      call at h
      exact .inr (same_use_ok C h ▸ (by simpa using hv))
    · exact .inl (is_dep_ok C h)
  · have h := all_ok.1 h3 d (by simpa using hd)
    call at h
    call at h
    rcases h with ⟨-, h⟩ | h
    · obtain ⟨u, hu, h⟩ := any_true h
      call at h
      exact .inr (is_dep_ok C h ▸ (by simpa using hu))
    · exact .inl ((C.digest_eq h).1 rfl)
  · have h := all_ok.1 h4 d (by simpa using hd)
    call at h
    call at h
    intro v hv
    have h := all_ok.1 h v (by simpa using hv)
    call at h
    rcases h with ⟨-, h⟩ | h
    · obtain ⟨u, hu, h⟩ := any_true h
      call at h
      exact .inr (same_use_ok C h ▸ (by simpa using hu))
    · exact .inl ((C.digest_eq h).1 rfl)

theorem dep_approvals_ok (C : Correct H W) {h₀ : S} (h : guest.dep_approvals H h₀ j inp = ok true) :
    ∀ d ∈ inp.deps.val, d.owner = j.owner ∨ H.approved h₀ d.owner .Cite d = ok true := by
  call at h
  intro d hd
  have h := all_ok.1 h d (by simpa using hd)
  call at h
  rcases h with ⟨-, h⟩ | h
  · exact .inr h
  · exact .inl ((C.digest_eq h).1 rfl)

theorem final_approval_ok {h₀ : S} (h : guest.final_approval H h₀ j = ok true)
    (hp : j.is_public = true) : H.approved h₀ j.owner .Publish j = ok true := by
  unfold guest.final_approval at h
  simpa [hp] using h

/-- Every check of the guest passes. -/
structure Passed (H : host.Host S N T D K M) (h₀ : S) (j : data.Journal D K M)
    (inp : data.Input N T D K M) : Prop where
  shape : guest.shape H inp = ok true
  env_root : guest.env_root H j inp = ok true
  env_opened : guest.env_opened H inp = ok true
  env_closed : guest.env_closed H inp = ok true
  dep_receipts : guest.dep_receipts H h₀ inp = ok true
  deps_same_image : guest.deps_same_image H j inp = ok true
  deps_same_env : guest.deps_same_env H j inp = ok true
  deps_private : guest.deps_private H inp = ok true
  opened_on_root : guest.opened_on_root H inp = ok true
  opened_closed : guest.opened_closed H inp = ok true
  deps_used : guest.deps_used H inp = ok true
  own_entries : guest.own_entries H inp = ok true
  fresh : guest.fresh H inp = ok true
  not_reserved : guest.not_reserved H inp = ok true
  names_unique : guest.names_unique H inp = ok true
  user_kinds : guest.user_kinds H inp = ok true
  kernels_accept : guest.kernels_accept H j inp = ok true
  axioms_ok : guest.axioms_ok H inp = ok true
  exports_in : guest.exports_in H inp = ok true
  iface_cone : guest.iface_cone H inp = ok true
  cone_closed : guest.cone_closed H inp = ok true
  iface : guest.iface H j inp = ok true
  kernels : guest.kernels H j inp = ok true
  uses : guest.uses H j inp = ok true
  dep_approvals : guest.dep_approvals H h₀ j inp = ok true
  final_approval : guest.final_approval H h₀ j = ok true
  kernels_nonempty : j.kernels.val ≠ []

theorem step_ok {ε : Type} {b : Result Bool} {r : Result (core.result.Result Unit ε)} {e : ε} :
    (do let x ← b; if x then r else ok (core.result.Result.Err e)) = ok (.Ok ()) ↔
      b = ok true ∧ r = ok (.Ok ()) := by
  rw [bind_eq_ok]
  constructor
  · rintro ⟨x, hx, h⟩; cases x <;> simp at h; exact ⟨hx, h⟩
  · rintro ⟨hx, h⟩; exact ⟨true, hx, by simpa using h⟩

theorem test_ok {ε : Type} {b : Bool} {r : Result (core.result.Result Unit ε)} {e : ε} :
    (if b then r else ok (core.result.Result.Err e)) = ok (.Ok ()) ↔ b = true ∧ r = ok (.Ok ()) := by
  cases b <;> simp

/-- **`guest::check` runs every check.** -/
theorem check_ok {h₀ : S} (h : guest.check H h₀ j inp = ok (.Ok ())) : Passed H h₀ j inp := by
  unfold guest.check at h
  simp only [step_ok] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h⟩ := h
  refine ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, fun h0 ↦ ?_⟩
  split at h
  · simp at h
  · next hn => exact hn (usize_ext (by simp [h0]))

end

end MarginCore
