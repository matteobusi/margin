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
  obtain ⟨n, hn, s, ⟨-, hs⟩, h⟩ := h
  rw [env_len_ok hn] at hs
  obtain ⟨t, ht, h⟩ := all_prefix_ok h k y (by rw [hs, List.getElem?_take_of_lt hk, hy])
  call at h
  intro m hm
  have h := all_ok.1 h m (by simpa using hm)
  have h : (do let b ← list.mem H m y.names.deref; if b then ok true else guest.defined H m t) = ok true := h
  rw [or_ok] at h
  rcases h with h | ⟨-, h⟩
  · exact .inl (by simpa using (mem_ok C h).1 rfl)
  · right
    obtain ⟨z, hz, hmz⟩ := (defined_ok C h).1 rfl
    rw [ht, hs, List.take_take, Nat.min_eq_left hk.le] at hz
    exact ⟨z, hz, hmz⟩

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
  call at h
  obtain ⟨n', hn', s, ⟨-, hs⟩, h⟩ := h
  rcases h with ⟨-, h⟩ | h
  · right
    rcases h with ⟨-, l', hl', h⟩ | h
    · right
      rw [idx_val, hl, Option.some.injEq] at hl'
      subst hl'
      intro s' hs'
      have h := all_ok.1 h s' (by simpa using hs')
      call at h
      call at h
      obtain ⟨i, hi, h⟩ := any_below_true h
      call at h
      obtain ⟨a, ha, b, hb, z, hz, hmem, l', hl', h⟩ := h
      rw [add_ok hb, env_len_ok ha] at hz
      obtain ⟨s'', hs'', he⟩ := is_source_ok h
      exact ⟨i.val, by simpa using hi, z, l', hz, hl', by simpa using (mem_ok C hmem).1 rfl,
        s'', by simpa using hs'', he⟩
    · exact .inl (by simpa using (mem_ok C h).1 rfl)
  · left
    rw [env_len_ok hn'] at hs
    rw [← hs]; exact (defined_ok C h).1 rfl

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

theorem names_unique_ok (C : Correct H W) (h : guest.names_unique H inp = ok true) :
    (inp.items.val.flatMap (·.names.val)).Nodup := by
  call at h
  have key : ∀ k y, inp.items.val[k]? = some y → y.names.val.Nodup ∧
      ∀ n ∈ y.names.val, ∀ z ∈ inp.items.val.take k, n ∉ z.names.val := by
    intro k y hy
    obtain ⟨t, ht, h⟩ := all_prefix_ok h k y (by simpa using hy)
    call at h
    have h : ∀ i x, y.names.val[i]? = some x → x ∉ y.names.val.take i ∧ ∀ z ∈ t.val, x ∉ z.names.val := by
      intro i x hx
      obtain ⟨u, hu, h⟩ := all_prefix_ok h i x (by simpa using hx)
      call at h
      simp at h
      obtain ⟨h1, h2⟩ := h
      have h1 := mem_ok C h1
      have h2 := defined_ok C h2
      simp only [Bool.false_eq_true, false_iff, not_exists, not_and, hu, deref_val] at h1 h2
      exact ⟨h1, h2⟩
    refine ⟨List.pairwise_iff_getElem.2 fun i i' hi hi' hlt he ↦ ?_, fun n hn z hz ↦ ?_⟩
    · refine (h i' _ (List.getElem?_eq_getElem hi')).1 (he ▸ ?_)
      exact List.mem_take_iff_getElem.2 ⟨i, by omega, rfl⟩
    · obtain ⟨i, hi⟩ := List.getElem?_of_mem hn
      exact (h i n hi).2 z (by simpa [ht] using hz)
  rw [List.nodup_flatMap]
  refine ⟨fun y hy ↦ ?_, List.pairwise_iff_getElem.2 fun i i' hi hi' hlt ↦ ?_⟩
  · obtain ⟨k, hk⟩ := List.getElem?_of_mem hy
    exact (key k y hk).1
  · intro n hn hn'
    exact (key i' _ (List.getElem?_eq_getElem hi')).2 n hn' _
      (List.mem_take_iff_getElem.2 ⟨i, by omega, rfl⟩) hn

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

end

end MarginCore
