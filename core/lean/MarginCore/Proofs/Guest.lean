/-
# Proofs: the core's guest passes layer 2's checks

If `guest::check` passes on journal `j` and an input, then `j` is the journal of layer 2's
guest on that input (`out_read`), and every check of layer 2 holds (`checks_read`).
-/
module

public import MarginCore.Proofs.Checks

@[expose] public section

namespace MarginCore

open Aeneas Aeneas.Std StrandsLean
open margin_core
open MarginModel hiding Input Opening Source
open MarginModel.Formats (DeclForm)

variable {N E T S D K M : Type} [DeclForm N E T] {H : host.Host S N T D K M}
  {W : Ideal N E T D K M}

/-! ## Items and entries -/

theorem assumed_header (d : T) (h : DeclForm.assumed d = true) : DeclForm.header d = d :=
  (DeclForm.assumed_kind d h).elim (DeclForm.header_other d) fun h ↦ (DeclForm.stmt_fixed d h).1

/-- The entry of a declaration and that of its `entry(d)` are the same. -/
theorem meaning_entry (d : T) (ns ax : List N) :
    (meaning (declOf (DeclForm.entry d) ns ax) : Entry (syn N E T)) = meaning (declOf d ns ax) := by
  by_cases ht : DeclForm.kind d = .thm
  · have he : DeclForm.entry d = DeclForm.header d := by rw [DeclForm.entry_thm, if_pos ht]
    have hs := DeclForm.header_stmt d (by rw [ht]; decide)
    simp [meaning, declOf, he, DeclForm.key_header, DeclForm.kind_header, ht,
      (DeclForm.stmt_fixed _ hs).1]
  · rw [DeclForm.entry_thm, if_neg ht]

theorem itemEntry_names {y : data.Item N T} (h : y.names.val = DeclForm.key y.decl :: y.names.val.tail) :
    (itemEntry y : Entry (syn N E T)).names = y.names.val := by
  conv_rhs => rw [h]
  rfl

theorem itemEntry_refs {y : data.Item N T} (h : ∀ n, n ∈ y.refs.val ↔ n ∈ DeclForm.refs y.decl)
    {n : N} (hn : n ∈ (itemEntry y : Entry (syn N E T)).refs) : n ∈ y.refs.val := by
  rw [h]
  simp only [Entry.refs, itemEntry, meaning, declOf] at hn
  rcases List.mem_append.1 hn with hn | hn
  · exact DeclForm.refs_header _ hn
  · split at hn
    · next b hb => split at hb <;> simp at hb; exact hb ▸ hn
    · simp at hn

theorem IsRead.mem_refs {y : data.Item N T} (h : IsRead y) {n : N} (hn : n ∈ y.refs.val) :
    n ∈ (itemEntry y : Entry (syn N E T)).refs := by
  have hn := (h.refs n).1 hn
  simp only [Entry.refs, itemEntry, meaning, declOf]
  by_cases hb : (DeclForm.kind y.decl == .thm || DeclForm.assumed y.decl) = true
  · refine List.mem_append_left _ ?_
    show n ∈ DeclForm.refs (DeclForm.header y.decl)
    have : DeclForm.header y.decl = y.decl := by
      rcases Bool.or_eq_true _ _ ▸ hb with hk | ha
      · have hk : DeclForm.kind y.decl = .thm := by simpa using hk
        have := h.entry
        rwa [DeclForm.entry_thm, if_pos hk] at this
      · exact assumed_header _ ha
    rwa [this]
  · refine List.mem_append_right _ ?_
    simp only [hb]
    exact hn

theorem IsRead.entryOf {y : data.Item N T} (h : IsRead y) :
    (itemEntry y : Entry (syn N E T)) = entryOf y.decl y.axioms.val := by
  simp only [itemEntry, MarginCore.entryOf, h.names]

/-! ## Environments -/

/-- The first of a list of declarations with unique names that defines `n` is the one that
does. -/
theorem find_names {l : List (EnvItem N T)} (hu : (l.flatMap (·.names)).Nodup) {d : EnvItem N T}
    (hd : d ∈ l) {n : N} (hn : n ∈ d.names) [DecidablePred fun e : EnvItem N T ↦ n ∈ e.names] :
    l.find? (fun e ↦ n ∈ e.names) = some d := by
  induction l with
  | nil => cases hd
  | cons a l ih =>
    simp only [List.flatMap_cons, List.nodup_append] at hu
    rcases List.mem_cons.1 hd with rfl | hd
    · exact List.find?_cons_of_pos (by simpa using hn)
    · rw [List.find?_cons_of_neg]
      · exact ih hu.2.1 hd
      · intro ha
        exact hu.2.2 n (by simpa using ha) n (List.mem_flatMap.2 ⟨d, hd, hn⟩) rfl

/-- The environment that a correct root commits, and what layer 2 reads in it. -/
theorem env_of_good {e : Hash} (h : (params H W).GoodEnv e) : ∃ C : Env N T, C.WellFormed W ∧
    C.root W = e ∧ (∀ d ∈ C.decls, ∀ n ∈ d.names,
      (params H W).envDecl e n = some (declOf d.full d.names d.axioms)) ∧
    ∀ n, (∀ d ∈ C.decls, n ∉ d.names) → (params H W).envDecl e n = none := by
  have h' : ∃ C : Env N T, C.WellFormed W ∧ C.root W = e := h
  refine ⟨h'.choose, h'.choose_spec.1, h'.choose_spec.2, fun d hd n hn ↦ ?_, fun n hn ↦ ?_⟩
  · simp only [params, h', ↓reduceDIte]
    rw [find_names h'.choose_spec.1.names_once hd hn]; rfl
  · simp only [params, h', ↓reduceDIte, Option.map_eq_none_iff, List.find?_eq_none]
    simpa using hn

theorem envDecl_bad {e : Hash} (h : ¬ (params H W).GoodEnv e) (n : N) :
    (params H W).envDecl e n = none := by
  have h' : ¬ ∃ C : Env N T, C.WellFormed W ∧ C.root W = e := h
  simp only [params, h', ↓reduceDIte]

/-! ## The run -/

section

variable {x : RunInput N T D K M} {h₀ : S}

/-- Item `k` of the environment, its proof, and what the checks say of them. -/
theorem env_item (C : Correct H W) (hp : Passed H h₀ x.journal x.input) {y : data.Item N T}
    (hy : y ∈ x.envItems) : ∃ (k : ℕ) (p : data.EnvProof D), x.input.items.val[k]? = some y ∧
      x.input.env_proofs.val[k]? = some p ∧ EnvItemOK H W x.input y p := by
  obtain ⟨k, hk⟩ := List.getElem?_of_mem hy
  have hlt := (List.getElem?_eq_some_iff.1 hk).1
  simp only [RunInput.envItems, List.length_take] at hlt
  have hk' : x.input.items.val[k]? = some y := by
    rwa [RunInput.envItems, List.getElem?_take_of_lt (by omega)] at hk
  exact ⟨k, _, hk', List.getElem?_eq_getElem (by omega),
    env_opened_ok C hp.env_opened k y _ hk' (List.getElem?_eq_getElem (by omega))⟩

/-- Positions of items with a name in common are the same. -/
theorem same_pos (C : Correct H W) (hp : Passed H h₀ x.journal x.input) {k k' : ℕ}
    {y y' : data.Item N T} (hy : x.input.items.val[k]? = some y) (hy' : x.input.items.val[k']? = some y')
    {n : N} (hn : n ∈ y.names.val) (hn' : n ∈ y'.names.val) : k = k' := by
  have hu := (List.nodup_flatMap.1 (names_unique_ok C hp.names_unique)).2
  obtain ⟨h1, rfl⟩ := List.getElem?_eq_some_iff.1 hy
  obtain ⟨h2, rfl⟩ := List.getElem?_eq_some_iff.1 hy'
  rcases Nat.lt_trichotomy k k' with h | h | h
  · exact absurd hn' (fun hn' ↦ List.pairwise_iff_getElem.1 hu k k' h1 h2 h hn hn')
  · exact h
  · exact absurd hn (fun hn ↦ List.pairwise_iff_getElem.1 hu k' k h2 h1 h hn' hn)

/-- What `readInput` takes an environment item for. -/
noncomputable def envDeclOf (H : host.Host S N T D K M) (W : Ideal N E T D K M)
    (x : RunInput N T D K M) (y : data.Item N T) : Decl (syn N E T) :=
  ((params H W).envDecl (W.digest x.journal.env) (DeclForm.key y.decl)).getD
    (declOf y.decl y.names.val y.axioms.val)

/-- **An environment item stands for the environment's declaration**: with the same names,
safe, given to the kernels as the item; and, over a correct environment, it is what each
of its names means there. -/
theorem env_decl (C : Correct H W) (hp : Passed H h₀ x.journal x.input) {y : data.Item N T}
    (hy : y ∈ x.envItems) :
    (envDeclOf H W x y).names = y.names.val ∧ (envDeclOf H W x y).safe = true ∧
    (x.read H W).envEntry (envDeclOf H W x y) = itemEntry y ∧
    ((params H W).GoodEnv (W.digest x.journal.env) → ∀ n ∈ y.names.val,
      (params H W).envDecl (W.digest x.journal.env) n = some (envDeclOf H W x y)) := by
  obtain ⟨k, p, hk, hkp, ok⟩ := env_item C hp hy
  have hkey : DeclForm.key y.decl ∈ y.names.val := by rw [ok.key]; simp
  -- Whether the kernels are given the statement only.
  have hstmt : DeclForm.key y.decl ∈ (x.read H W).stmtOnly ↔ p.full ≠ none := by
    simp only [RunInput.read, List.mem_filterMap, Option.map_eq_some_iff, Prod.exists]
    constructor
    · rintro ⟨y', p', hm, f, hf, he⟩
      obtain ⟨k', hk'⟩ := List.getElem?_of_mem hm
      obtain ⟨h1, h2⟩ := List.getElem?_zip_eq_some.1 hk'
      have hlt := (List.getElem?_eq_some_iff.1 h1).1
      simp only [RunInput.envItems, List.length_take] at hlt
      rw [RunInput.envItems, List.getElem?_take_of_lt (by omega)] at h1
      have ok' := env_opened_ok C hp.env_opened k' y' p' h1 h2
      obtain rfl := same_pos C hp hk h1 hkey (he ▸ by rw [ok'.key]; simp)
      rw [hkp] at h2; cases h2
      simp [hf]
    · intro hf
      obtain ⟨f, hf⟩ := Option.ne_none_iff_exists'.1 hf
      have hlt := (List.getElem?_eq_some_iff.1 hkp).1
      refine ⟨y, p, List.mem_of_getElem? (i := k) (List.getElem?_zip_eq_some.2 ⟨?_, hkp⟩), f, hf, rfl⟩
      rw [RunInput.envItems, List.getElem?_take_of_lt hlt, hk]
  -- The item, taken for itself.
  have self : envDeclOf H W x y = declOf y.decl y.names.val y.axioms.val →
      (envDeclOf H W x y).names = y.names.val ∧ (envDeclOf H W x y).safe = true ∧
      (x.read H W).envEntry (envDeclOf H W x y) = itemEntry y := by
    intro he
    rw [he]
    refine ⟨by conv_rhs => rw [ok.key]; rfl, ok.safe, ?_⟩
    unfold MarginModel.Input.envEntry
    split
    · next hm =>
      have hs := ok.stmt (hstmt.1 hm)
      simp [Entry.stmtOnly, itemEntry, meaning, declOf, DeclForm.assumed_stmt _ hs]
    · rfl
  by_cases hge : (params H W).GoodEnv (W.digest x.journal.env)
  swap
  · have hn := self (by simp [envDeclOf, envDecl_bad hge])
    exact ⟨hn.1, hn.2.1, hn.2.2, fun h ↦ absurd h hge⟩
  obtain ⟨Cn, wf, hroot, hdecl, -⟩ := env_of_good hge
  -- The item's leaf is a leaf of the environment.
  obtain ⟨leaf, hl, hnone, hsome⟩ := ok.leaf
  rw [Env.root, ← env_root_ok C hp.env_root] at hroot
  obtain ⟨ht, hc, -, -⟩ := W.envRoot_inj hroot
  have hidx := on_root_index C hl ht (by simpa using hc)
  rw [List.getElem?_map] at hidx
  obtain ⟨d, hd, hd'⟩ := Option.map_eq_some_iff.1 hidx
  have hd := List.mem_of_getElem? hd
  cases hf : p.full with
  | none =>
    rw [hnone hf] at hd'
    obtain ⟨-, h2, h3, h4⟩ := W.envDecl_inj hd'
    have h2 := W.decl_inj h2
    have hv : ∀ n ∈ y.names.val, (params H W).envDecl (W.digest x.journal.env) n =
        some (declOf y.decl y.names.val y.axioms.val) := by
      intro n hn
      rw [hdecl d hd n (h4 ▸ hn), h2, h3, h4]
    have he : envDeclOf H W x y = declOf y.decl y.names.val y.axioms.val := by
      rw [envDeclOf, hv _ hkey]; rfl
    exact ⟨(self he).1, (self he).2.1, (self he).2.2, fun _ n hn ↦ by rw [hv n hn, he]⟩
  | some f =>
    rw [hsome f hf] at hd'
    obtain ⟨h1, -, h3, h4⟩ := W.envDecl_inj hd'
    have hv : ∀ n ∈ y.names.val, (params H W).envDecl (W.digest x.journal.env) n =
        some (declOf d.full y.names.val y.axioms.val) := by
      intro n hn
      rw [hdecl d hd n (h4 ▸ hn), h3, h4]
    have he : envDeclOf H W x y = declOf d.full y.names.val y.axioms.val := by
      rw [envDeclOf, hv _ hkey]; rfl
    have hkd : DeclForm.key d.full = DeclForm.key y.decl := by rw [← h1, DeclForm.key_header]
    have hs := ok.stmt (by simp [hf])
    refine ⟨?_, ?_, ?_, fun _ n hn ↦ by rw [hv n hn, he]⟩
    · rw [he]; conv_rhs => rw [ok.key]
      simp [Decl.names, declOf, hkd]
    · rw [he]
      show DeclForm.safe d.full = true
      rw [← DeclForm.safe_header, h1]; exact ok.safe
    · rw [he]
      unfold MarginModel.Input.envEntry
      rw [if_pos (by show DeclForm.key d.full ∈ _; rw [hkd]; exact hstmt.2 (by simp [hf]))]
      simp [Entry.stmtOnly, itemEntry, meaning, declOf, DeclForm.assumed_stmt _ hs, hkd, h1,
        (DeclForm.stmt_fixed _ hs).1]
      rw [← h1, DeclForm.kind_header]

end

end MarginCore
