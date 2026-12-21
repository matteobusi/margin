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
  · have he : DeclForm.entry d = DeclForm.header d := by rw [DeclForm.entry_thm, ite_eq_left ht]
    have hs := DeclForm.header_stmt d (by rw [ht]; decide)
    simp [meaning, declOf, he, DeclForm.key_header, DeclForm.kind_header, ht,
      (DeclForm.stmt_fixed _ hs).1]
  · rw [DeclForm.entry_thm, ite_eq_right ht]

theorem itemEntry_names {y : data.Item N T} (h : y.names.val = DeclForm.key y.decl :: y.names.val.tail) :
    (itemEntry y : Entry (syn N E T)).names = y.names.val := by
  conv_rhs => rw [h]
  rfl

theorem some_of_ite {α : Type} {c : Prop} [Decidable c] {a b : α}
    (h : (if c then none else some a) = some b) : a = b := by
  split at h <;> simp_all

theorem itemEntry_refs {y : data.Item N T} (h : ∀ n, n ∈ y.refs.val ↔ n ∈ DeclForm.refs y.decl)
    {n : N} (hn : n ∈ (itemEntry y : Entry (syn N E T)).refs) : n ∈ y.refs.val := by
  rw [h]
  simp only [Entry.refs, itemEntry, meaning, declOf] at hn
  rcases List.mem_append.1 hn with hn | hn
  · exact DeclForm.refs_header _ hn
  · split at hn
    · next b hb => exact some_of_ite hb ▸ hn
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
        rwa [DeclForm.entry_thm, ite_eq_left hk] at this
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
    (hd : d ∈ l) {n : N} (hn : n ∈ d.names) (dec : ∀ e : EnvItem N T, Decidable (n ∈ e.names)) :
    l.find? (fun e ↦ @decide _ (dec e)) = some d := by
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
    rw [find_names h'.choose_spec.1.names_once hd hn _]; rfl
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
    refine ⟨(by conv_rhs => rw [ok.key]
                rfl), ok.safe, ?_⟩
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
      rw [ite_eq_left (by show DeclForm.key d.full ∈ _; rw [hkd]; exact hstmt.2 (by simp [hf]))]
      simp [Entry.stmtOnly, itemEntry, meaning, declOf, DeclForm.assumed_stmt _ hs, hkd, h1,
        (DeclForm.stmt_fixed _ hs).1]
      rw [← h1, DeclForm.kind_header]

/-! ### The items of a run -/

theorem map_fst_zip' {α β : Type} (l : List α) (l' : List β) :
    (l.zip l').map Prod.fst = l.take l'.length := by
  induction l generalizing l' with
  | nil => simp
  | cons a l ih => cases l' <;> simp [ih]

/-- What every item of the run has: its names, its own first; and its references. -/
structure ItemOK (y : data.Item N T) : Prop where
  key : y.names.val = DeclForm.key y.decl :: y.names.val.tail
  refs : ∀ n, n ∈ y.refs.val ↔ n ∈ DeclForm.refs y.decl

theorem IsRead.item {y : data.Item N T} (h : IsRead y) : ItemOK y := ⟨h.key, h.refs⟩

/-- An item of the run's own declarations, opened or the module's, is read. -/
theorem pool_read (C : Correct H W) (hp : Passed H h₀ x.journal x.input) {k : ℕ}
    {y : data.Item N T} (hy : x.input.items.val[k]? = some y)
    (hk : x.input.env_proofs.val.length ≤ k) : IsRead y := by
  have hs := (shape_ok hp.shape).1
  have hlt := (List.getElem?_eq_some_iff.1 hy).1
  by_cases ho : k < x.input.env_proofs.val.length + x.input.opened.val.length
  · have hl := List.getElem?_eq_getElem (l := x.input.opened.val)
      (i := k - x.input.env_proofs.val.length) (by omega)
    exact (opened_on_root_ok C hp.opened_on_root _ y _ (by rw [← hy]; congr 1; omega) hl).read
  · have hl := List.getElem?_eq_getElem (l := x.input.own.val)
      (i := k - (x.input.env_proofs.val.length + x.input.opened.val.length)) (by omega)
    exact (own_entries_ok C hp.own_entries _ y _ (by rw [← hy]; congr 1; omega) hl).read

theorem item_ok (C : Correct H W) (hp : Passed H h₀ x.journal x.input) {y : data.Item N T}
    (hy : y ∈ x.input.items.val) : ItemOK y := by
  obtain ⟨k, hk⟩ := List.getElem?_of_mem hy
  by_cases he : x.input.env_proofs.val.length ≤ k
  · exact (pool_read C hp hk he).item
  · have : y ∈ x.envItems := List.mem_of_getElem? (i := k) (by
      rw [RunInput.envItems, List.getElem?_take_of_lt (by omega), hk])
    obtain ⟨_, _, _, _, ok⟩ := env_item C hp this
    exact ⟨ok.key, ok.refs⟩

/-- The names of items, as entries, are the items' names. -/
theorem names_items (C : Correct H W) (hp : Passed H h₀ x.journal x.input) {l : List (data.Item N T)}
    (hl : l ⊆ x.input.items.val) :
    names (l.map itemEntry : List (Entry (syn N E T))) = l.flatMap (·.names.val) := by
  rw [names, List.flatMap_map]
  exact List.flatMap_congr fun y hy ↦ itemEntry_names (item_ok C hp (hl hy)).key

theorem read_env (C : Correct H W) (hp : Passed H h₀ x.journal x.input) :
    (x.read H W).envOpened.map (x.read H W).envEntry = x.envItems.map itemEntry := by
  show (x.envItems.map (envDeclOf H W x)).map _ = _
  rw [List.map_map]
  exact List.map_congr_left fun y hy ↦ (env_decl C hp hy).2.2.1

theorem read_opened : (x.read H W).opened.map (·.entry) =
    (x.poolItems.take x.input.opened.val.length).map itemEntry := by
  rw [← map_fst_zip', List.map_map]
  show ((x.poolItems.zip x.input.opened.val).map _).map _ = _
  rw [List.map_map]; rfl

/-- A module declaration, with its item. -/
theorem read_user (C : Correct H W) (hp : Passed H h₀ x.journal x.input) {d : Decl (syn N E T)}
    (hd : d ∈ (x.read H W).user) : ∃ k y w,
      x.input.items.val[x.input.env_proofs.val.length + x.input.opened.val.length + k]? = some y ∧
      x.input.own.val[k]? = some w ∧ OwnOK y w ∧ d = declOf w.full y.names.val y.axioms.val := by
  obtain ⟨⟨y, w⟩, hm, rfl⟩ := List.mem_map.1 hd
  obtain ⟨k, hk⟩ := List.getElem?_of_mem hm
  obtain ⟨h1, h2⟩ := List.getElem?_zip_eq_some.1 hk
  rw [RunInput.ownItems, RunInput.poolItems, List.getElem?_drop, List.getElem?_drop, ← Nat.add_assoc] at h1
  exact ⟨k, y, w, h1, h2, own_entries_ok C hp.own_entries k y w h1 h2, rfl⟩

theorem meaning_own {y : data.Item N T} {w : data.Own N T D} (h : OwnOK y w) :
    (meaning (declOf w.full y.names.val y.axioms.val) : Entry (syn N E T)) = itemEntry y := by
  rw [itemEntry, h.entry, meaning_entry]

theorem read_own (C : Correct H W) (hp : Passed H h₀ x.journal x.input) :
    (x.read H W).user.map meaning = x.ownItems.map itemEntry := by
  have hs := (shape_ok hp.shape).1
  have hl : x.ownItems.take x.input.own.val.length = x.ownItems := by
    rw [List.take_of_length_le]
    simp only [RunInput.ownItems, RunInput.poolItems, List.length_drop]; omega
  rw [← hl, ← map_fst_zip', List.map_map]
  show ((x.ownItems.zip x.input.own.val).map _).map _ = _
  rw [List.map_map]
  refine List.map_congr_left fun ⟨y, w⟩ hm ↦ ?_
  obtain ⟨k, hk⟩ := List.getElem?_of_mem hm
  obtain ⟨h1, h2⟩ := List.getElem?_zip_eq_some.1 hk
  rw [RunInput.ownItems, RunInput.poolItems, List.getElem?_drop, List.getElem?_drop, ← Nat.add_assoc] at h1
  exact meaning_own (own_entries_ok C hp.own_entries k y w h1 h2)

theorem read_context (C : Correct H W) (hp : Passed H h₀ x.journal x.input) :
    (x.read H W).context =
      (x.input.items.val.take (x.input.env_proofs.val.length + x.input.opened.val.length)).map itemEntry := by
  rw [MarginModel.Input.context, read_env C hp, read_opened, ← List.map_append, List.take_add]
  rfl

theorem read_pool (C : Correct H W) (hp : Passed H h₀ x.journal x.input) :
    (x.read H W).pool = x.poolItems.map itemEntry := by
  rw [MarginModel.Input.pool, read_opened, read_own C hp, ← List.map_append]
  congr 1; exact List.take_append_drop _ _

theorem read_all (C : Correct H W) (hp : Passed H h₀ x.journal x.input) :
    (x.read H W).context ++ (x.read H W).user.map meaning = x.input.items.val.map itemEntry := by
  rw [read_context C hp, read_own C hp, ← List.map_append]
  congr 1
  rw [RunInput.ownItems, RunInput.poolItems, List.drop_drop]
  exact List.take_append_drop _ _

theorem read_envNames (C : Correct H W) (hp : Passed H h₀ x.journal x.input) :
    (x.read H W).envNames = x.envItems.flatMap (·.names.val) := by
  show (x.envItems.map (envDeclOf H W x)).flatMap _ = _
  rw [List.flatMap_map]
  exact List.flatMap_congr fun y hy ↦ (env_decl C hp hy).1

theorem read_names (C : Correct H W) (hp : Passed H h₀ x.journal x.input) :
    (x.read H W).names = x.poolItems.flatMap (·.names.val) := by
  rw [MarginModel.Input.names, read_pool C hp, names_items C hp (l := x.poolItems) (List.drop_subset _ _)]

/-- What an entry of the run is a name of: the one item that defines it. -/
theorem resolve_item (C : Correct H W) (hp : Passed H h₀ x.journal x.input) {y : data.Item N T}
    (hy : y ∈ x.input.items.val) {n : N} (hn : n ∈ y.names.val) :
    resolve ((x.read H W).context ++ (x.read H W).user.map meaning) n = some (itemEntry y) := by
  rw [read_all C hp]
  have hu := names_unique_ok C hp.names_unique
  have key : ∀ l : List (data.Item N T), l ⊆ x.input.items.val → (l.flatMap (·.names.val)).Nodup →
      y ∈ l → resolve (l.map itemEntry : List (Entry (syn N E T))) n = some (itemEntry y) := by
    intro l
    induction l with
    | nil => intro _ _ h; cases h
    | cons a l ih =>
      intro hs hu hy
      have ha := itemEntry_names (E := E) (item_ok C hp (hs (List.mem_cons_self ..))).key
      simp only [List.flatMap_cons, List.nodup_append] at hu
      rcases List.mem_cons.1 hy with rfl | hy
      · exact List.find?_cons_of_pos (by simpa [ha] using hn)
      · rw [resolve, List.map_cons, List.find?_cons_of_neg]
        · exact ih (fun z hz ↦ hs (List.mem_cons_of_mem _ hz)) hu.2.1 hy
        · intro h
          exact hu.2.2 n (by simpa [ha] using h) n (List.mem_flatMap.2 ⟨y, hy, hn⟩) rfl
  exact key _ (fun _ h ↦ h) hu hy

/-! ### The interface -/

/-- The items of the interface. -/
def RunInput.ifaceItems (x : RunInput N T D K M) : List (data.Item N T) :=
  x.input.iface.val.filterMap fun p ↦ x.input.items.val[p.val]?

theorem read_iface : (x.read H W).iface = x.ifaceItems.map itemEntry := by
  show List.filterMap _ _ = _
  rw [RunInput.ifaceItems, List.map_filterMap]

/-- An item at a position of the interface is in the interface, of the run's own
declarations, and read. -/
theorem iface_item (C : Correct H W) (hp : Passed H h₀ x.journal x.input) {p : Usize}
    {y : data.Item N T} (h : p ∈ x.input.iface.val) (hy : x.input.items.val[p.val]? = some y) :
    y ∈ x.ifaceItems ∧ y ∈ x.poolItems ∧ IsRead y := by
  have hk := (shape_ok hp.shape).2 p h
  refine ⟨List.mem_filterMap.2 ⟨p, h, hy⟩, List.mem_of_getElem? (i := p.val - x.input.env_proofs.val.length) ?_,
    pool_read C hp hy hk⟩
  rw [RunInput.poolItems, List.getElem?_drop, ← hy]; congr 1; omega

theorem ifaceLeaves_read (C : Correct H W) (hp : Passed H h₀ x.journal x.input) :
    ifaceLeaves (params H W) (x.read H W) =
      x.ifaceItems.mapIdx (leafOf W x.journal.is_public x.input.salt) := by
  have hr : ∀ y ∈ x.ifaceItems, (itemEntry y : Entry (syn N E T)) = entryOf y.decl y.axioms.val := by
    intro y hy
    obtain ⟨p, hp', hy⟩ := List.mem_filterMap.1 hy
    exact (iface_item C hp hp' hy).2.2.entryOf
  rw [ifaceLeaves, read_iface]
  refine List.ext_getElem? fun i ↦ ?_
  have hpub : (x.read H W).isPublic = x.journal.is_public := rfl
  have hsalt : ∀ k, (params H W).leafSalt (x.read H W).salt k = W.leafSalt (W.digest x.input.salt) k :=
    fun _ ↦ rfl
  cases hi : x.ifaceItems[i]? with
  | none => split <;> simp [List.getElem?_mapIdx, hi]
  | some y =>
    have := hr y (List.mem_of_getElem? hi)
    split <;> simp_all [List.getElem?_mapIdx, leafOf]

/-! ### The journal -/

theorem sorted_ext {α : Type} {r : α → α → Prop} (ht : ∀ a b c, r a b → r b c → r a c)
    (hi : ∀ a, ¬ r a a) {l l' : List α} (h : l.Pairwise r) (h' : l'.Pairwise r)
    (hm : ∀ a, a ∈ l ↔ a ∈ l') : l = l' := by
  have nd : ∀ {l : List α}, l.Pairwise r → l.Nodup := fun h ↦
    List.Pairwise.imp (S := (· ≠ ·)) (fun {a b} hab he ↦ hi a (by rw [← he] at hab; exact hab)) h
  exact ((List.perm_ext_iff_of_nodup (nd h) (nd h')).2 hm).eq_of_pairwise
    (fun a b _ _ hab hba ↦ (hi a (ht _ _ _ hab hba)).elim) h h'

theorem principal_inj {a b : D} : W.principal a = W.principal b ↔ a = b := by
  refine ⟨fun h ↦ W.digest_inj (Hash.id_injective ?_), fun h ↦ h ▸ rfl⟩
  simpa [Ideal.principal] using h

theorem use_inj {u v : data.Use D M} : W.use u = W.use v ↔ u = v := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  simp only [Ideal.use, Prod.mk.injEq] at h
  have h1 := W.digest_inj h.1
  have h2 := W.module_inj h.2.1
  have h3 := principal_inj.1 h.2.2
  cases u; cases v; simp_all

/-- `uses`, as layer 2 computes it. -/
theorem uses_read (C : Correct H W) (hp : Passed H h₀ x.journal x.input) :
    (params H W).arrange ((x.read H W).deps.flatMap (usesOf (x.read H W).owner)) =
      x.journal.uses.val.map W.use := by
  obtain ⟨h1, h2, h3⟩ := uses_ok C hp.uses
  have hm : ∀ u, u ∈ x.journal.uses.val.map W.use ↔
      u ∈ (x.read H W).deps.flatMap (usesOf (x.read H W).owner) := by
    intro u
    simp only [List.mem_flatMap, usesOf, List.mem_filter, bne_iff_ne]
    constructor
    · rintro hu
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hu
      obtain ⟨hne, d, hd, hor⟩ := h2 v hv
      refine ⟨W.journal d, List.mem_map_of_mem hd, ?_, fun h ↦ hne (principal_inj.1 h)⟩
      rcases hor with rfl | hor
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (List.mem_map_of_mem hor)
    · rintro ⟨d', hd', hu, hne⟩
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hd'
      rcases List.mem_cons.1 hu with rfl | hu
      · exact List.mem_map.2 ⟨depUse d, ((h3 d hd).1).resolve_left fun h ↦ hne (principal_inj.2 h), rfl⟩
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hu
        exact List.mem_map_of_mem (((h3 d hd).2 v hv).resolve_left fun h ↦ hne (principal_inj.2 h))
  have he : ∃ s : List _, s.Pairwise W.useLt ∧ ∀ u, u ∈ s ↔
      u ∈ (x.read H W).deps.flatMap (usesOf (x.read H W).owner) := ⟨_, h1, hm⟩
  simp only [params]
  rw [dite_eq_left he]
  exact sorted_ext (r := W.useLt) (fun _ _ _ ↦ W.useLt_trans) W.useLt_irrefl he.choose_spec.1 h1 fun a ↦
    (he.choose_spec.2 a).trans (hm a).symm

/-- **The journal is that of layer 2's guest** on the same input. -/
theorem out_read (C : Correct H W) (hp : Passed H h₀ x.journal x.input) :
    out (params H W) (x.read H W) = W.journal x.journal := by
  obtain ⟨h1, h2, h3⟩ := iface_ok C hp.iface fun p hp' z hz ↦ (iface_item C hp hp' hz).2.2.entry
  have hk : (x.read H W).kernels.filter (fun k ↦ (x.read H W).deps.all fun d ↦ decide (k ∈ d.kernels)) =
      x.journal.kernels.val.map W.kernel := by
    refine List.filter_eq_self.2 fun k' hk' ↦ ?_
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hk'
    refine List.all_eq_true.2 fun d' hd' ↦ ?_
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hd'
    exact decide_eq_true (List.mem_map_of_mem (kernels_ok C hp.kernels k hk d hd) :
      W.kernel k ∈ d.kernels.val.map W.kernel)
  have hl : (x.read H W).iface.length = x.journal.size.val := by
    rw [read_iface, h1, List.length_map, RunInput.ifaceItems]
    have : ∀ l : List Usize, (∀ p ∈ l, ∃ z, x.input.items.val[p.val]? = some z) →
        (l.filterMap fun p ↦ x.input.items.val[p.val]?).length = l.length := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih =>
        intro h
        obtain ⟨z, hz⟩ := h a (by simp)
        rw [List.filterMap_cons_some (f := fun p : Usize ↦ x.input.items.val[p.val]?) hz]
        simp [ih fun p hp ↦ h p (by simp [hp])]
    exact this _ h2
  have hc : (params H W).C.commit (ifaceLeaves (params H W) (x.read H W)) = W.digest x.journal.iface := by
    rw [ifaceLeaves_read C hp, h3]; rfl
  unfold out
  rw [hk, hl, hc, uses_read C hp]
  rfl

/-! ### The checks -/

/-- An opened declaration, with its item. -/
theorem read_opening (C : Correct H W) (hp : Passed H h₀ x.journal x.input) {k : ℕ}
    {o : MarginModel.Opening (params H W)} (ho : (x.read H W).opened[k]? = some o) :
    ∃ y l, x.input.items.val[x.input.env_proofs.val.length + k]? = some y ∧
      x.input.opened.val[k]? = some l ∧ OpenedOK H W x.input y l.val ∧
      o = ⟨itemEntry y, l.val.map (x.source H W y)⟩ := by
  have ho : ((x.poolItems.zip x.input.opened.val).map fun (y, l) ↦
    (⟨itemEntry y, l.val.map (x.source H W y)⟩ : MarginModel.Opening (params H W)))[k]? = some o := ho
  rw [List.getElem?_map] at ho
  obtain ⟨⟨y, l⟩, hk, rfl⟩ := Option.map_eq_some_iff.1 ho
  obtain ⟨h1, h2⟩ := List.getElem?_zip_eq_some.1 hk
  rw [RunInput.poolItems, List.getElem?_drop] at h1
  exact ⟨y, l, h1, h2, opened_on_root_ok C hp.opened_on_root k y l h1 h2, rfl⟩

/-- The journal that a source names. -/
theorem source_dep {y : data.Item N T} {s : data.Source D} {d : data.Journal D K M}
    (hd : x.input.deps.val[s.dep.val]? = some d) : (x.source H W y s).dep = W.journal d := by
  simp [RunInput.source, hd]

theorem source_proof {y : data.Item N T} {s : data.Source D} {d : data.Journal D K M}
    (hd : x.input.deps.val[s.dep.val]? = some d)
    (he : ∃ p, W.tree.climb p (W.tree.leaf (.priv (W.digest s.salt) (itemEntry y))) = (W.journal d).iface) :
    W.tree.climb (x.source H W y s).proof (W.tree.leaf (.priv (W.digest s.salt) (itemEntry y))) =
      (W.journal d).iface := by
  have key : ∀ (L r : Hash) (he : ∃ p, W.tree.climb p L = r) (dec : Decidable (∃ p, W.tree.climb p L = r)),
      W.tree.climb (@dite _ _ dec (fun h ↦ h.choose) fun _ ↦ []) L = r := by
    intro L r he dec
    rw [dite_eq_left he]; exact he.choose_spec
  have hg : x.input.deps.val[s.dep.val]?.getD x.journal = d := by rw [hd]; rfl
  subst hg
  exact key _ _ he _

theorem mem_split {α : Type} {l A B : List α} {a : α} (h : l = A ++ a :: B) :
    l[A.length]? = some a ∧ l.take A.length = A := by subst h; simp

theorem envOpened_holds (C : Correct H W) (hp : Passed H h₀ x.journal x.input) (w : Msg) :
    Check.envOpened.holds (params H W) w (x.read H W) := by
  intro d hd
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (show d ∈ x.envItems.map (envDeclOf H W x) from hd)
  obtain ⟨h1, h2, -, h4⟩ := env_decl C hp hy
  exact ⟨h2, fun hg n hn ↦ h4 hg n (h1 ▸ hn)⟩

theorem envClosed_holds (C : Correct H W) (hp : Passed H h₀ x.journal x.input) (w : Msg) :
    Check.envClosed.holds (params H W) w (x.read H W) := by
  intro A e B h n hn
  rw [read_env C hp] at h
  obtain ⟨h1, h2⟩ := mem_split h
  rw [List.getElem?_map] at h1
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h1
  have hlt := (List.getElem?_eq_some_iff.1 hy).1
  simp only [RunInput.envItems, List.length_take] at hlt
  rw [RunInput.envItems, List.getElem?_take_of_lt (by omega)] at hy
  have ok := item_ok C hp (List.mem_of_getElem? hy)
  rcases env_closed_ok C hp.env_closed _ y (by omega) hy n (itemEntry_refs ok.refs hn) with h | ⟨z, hz, h⟩
  · exact .inl (by rwa [itemEntry_names ok.key])
  · right
    rw [← h2, ← List.map_take, names_items C hp (l := x.envItems.take A.length)
      (fun a ha ↦ List.mem_of_mem_take (List.mem_of_mem_take ha))]
    refine List.mem_flatMap.2 ⟨z, ?_, h⟩
    rwa [RunInput.envItems, List.take_take, Nat.min_eq_left (by omega)]

theorem openedOnRoot_holds (C : Correct H W) (hp : Passed H h₀ x.journal x.input) (w : Msg) :
    Check.openedOnRoot.holds (params H W) w (x.read H W) := by
  intro o ho
  obtain ⟨k, hk⟩ := List.getElem?_of_mem ho
  obtain ⟨y, l, -, -, ok, rfl⟩ := read_opening C hp hk
  refine ⟨by simpa using ok.sources, fun s' hs' ↦ ?_⟩
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hs'
  obtain ⟨d, leaf, hd, hroot, hleaf⟩ := ok.leaf s hs
  rw [source_dep hd]
  refine ⟨List.mem_map_of_mem (List.mem_of_getElem? hd), ?_⟩
  have he : ∃ p, W.tree.climb p (W.tree.leaf (.priv (W.digest s.salt) (itemEntry y))) =
      (W.journal d).iface := by
    rw [ok.read.entryOf, ← hleaf]; exact on_root_path C hroot
  exact decide_eq_true (source_proof hd he)

theorem openedClosed_holds (C : Correct H W) (hp : Passed H h₀ x.journal x.input) :
    (x.read H W).openedClosed := by
  intro A o B h s' hs' n hn
  obtain ⟨h1, h2⟩ := mem_split h
  obtain ⟨y, l, hy, hl, ok, rfl⟩ := read_opening C hp h1
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hs'
  obtain ⟨d, -, hd, -⟩ := ok.leaf s hs
  rcases opened_closed_ok C hp.opened_closed _ y l hy hl n (itemEntry_refs ok.read.refs hn) with
    ⟨z, hz, h⟩ | h | h
  · exact .inl (read_envNames C hp ▸ List.mem_flatMap.2 ⟨z, hz, h⟩)
  · exact .inr (.inl (by rwa [itemEntry_names ok.read.key]))
  · obtain ⟨k', hk', z, l', hz, hl', hnz, s', hs', he⟩ := h s hs
    refine .inr (.inr ⟨⟨itemEntry z, l'.val.map (x.source H W z)⟩, ?_, ?_, ?_⟩)
    · rw [← h2]
      refine List.mem_of_getElem? (i := k') ?_
      rw [List.getElem?_take_of_lt hk']
      show ((x.poolItems.zip x.input.opened.val).map _)[k']? = _
      rw [List.getElem?_map, (List.getElem?_zip_eq_some (z := (z, l'))).2
        ⟨by rw [RunInput.poolItems, List.getElem?_drop, hz], hl'⟩]
      rfl
    · refine List.mem_map.2 ⟨x.source H W z s', List.mem_map_of_mem hs', ?_⟩
      rw [source_dep hd, source_dep (he ▸ hd)]
    · show n ∈ (itemEntry z).names
      rwa [itemEntry_names (item_ok C hp (List.mem_of_getElem? hz)).key]

theorem depsUsed_holds (hp : Passed H h₀ x.journal x.input) (w : Msg) :
    Check.depsUsed.holds (params H W) w (x.read H W) := by
  intro d' hd'
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 (show d' ∈ x.input.deps.val.map W.journal from hd')
  obtain ⟨k, hk⟩ := List.getElem?_of_mem hd
  obtain ⟨l, hl, s, hs, he⟩ := deps_used_ok hp.deps_used k d hk
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hl
  have hlt := (List.getElem?_eq_some_iff.1 hi).1
  have hsh := (shape_ok hp.shape).1
  obtain ⟨z, hz⟩ : ∃ z, x.poolItems[i]? = some z := ⟨_, List.getElem?_eq_getElem (by
    simp only [RunInput.poolItems, List.length_drop]; omega)⟩
  refine ⟨⟨itemEntry z, l.val.map (x.source H W z)⟩, ?_, ?_⟩
  · refine List.mem_of_getElem? (i := i) ?_
    show ((x.poolItems.zip x.input.opened.val).map _)[i]? = _
    rw [List.getElem?_map, (List.getElem?_zip_eq_some (z := (z, l))).2 ⟨hz, hi⟩]
    rfl
  · exact List.mem_map.2 ⟨_, List.mem_map_of_mem hs, source_dep (he ▸ hk)⟩

theorem fresh_holds (C : Correct H W) (hp : Passed H h₀ x.journal x.input) (w : Msg) :
    Check.fresh.holds (params H W) w (x.read H W) := by
  intro hg d hd n hn
  obtain ⟨k, y, w, hy, hw, ok, rfl⟩ := read_user C hp hd
  have hn : n ∈ y.names.val := by
    rw [ok.read.key]; simpa [Decl.names, declOf, ok.entry, DeclForm.key_entry] using hn
  obtain ⟨Cn, wf, hroot, -, hnone⟩ := env_of_good hg
  refine hnone n fun d hd hnd ↦ ?_
  obtain ⟨h, p, hh, ha⟩ := fresh_ok hp.fresh k y w hy hw n hn
  have hroot : Cn.root W = W.digest x.journal.env := hroot
  rw [Env.root, ← env_root_ok C hp.env_root] at hroot
  obtain ⟨-, -, ht, hc⟩ := W.envRoot_inj hroot
  exact is_absent_ok C wf.sorted ht hc ha (C.hash_name hh ▸ wf.complete d hd n hnd)

theorem kernelsAccept_holds (C : Correct H W) (hp : Passed H h₀ x.journal x.input) (w : Msg) :
    Check.kernelsAccept.holds (params H W) w (x.read H W) := by
  intro k' hk'
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 (show k' ∈ x.journal.kernels.val.map W.kernel from hk')
  obtain ⟨c, hc, h⟩ := kernels_accept_ok hp.kernels_accept k hk
  refine ⟨k, c, _, h, rfl, by rw [read_context C hp, hc], ?_⟩
  have hs := (shape_ok hp.shape).1
  rw [List.forall₂_iff_get]
  have hl : x.ownItems.length = x.input.own.val.length := by
    simp only [RunInput.ownItems, RunInput.poolItems, List.length_drop]; omega
  have hlu : (x.read H W).user.length = x.input.own.val.length := by
    show ((x.ownItems.zip x.input.own.val).map _).length = _
    simp [hl]
  refine ⟨by simpa using hlu, fun i hi hi' ↦ ?_⟩
  have hu : (x.read H W).user[i]? = some (x.read H W).user[i] := List.getElem?_eq_getElem hi
  have hu' : ((x.ownItems.zip x.input.own.val).map fun (y, w) ↦
      (declOf w.full y.names.val y.axioms.val : Decl (syn N E T)))[i]? = some (x.read H W).user[i] := hu
  rw [List.getElem?_map] at hu'
  obtain ⟨⟨y, v⟩, hz, he⟩ := Option.map_eq_some_iff.1 hu'
  obtain ⟨h1, h2⟩ := List.getElem?_zip_eq_some.1 hz
  rw [RunInput.ownItems, RunInput.poolItems, List.getElem?_drop, List.getElem?_drop, ← Nat.add_assoc] at h1
  have ok := own_entries_ok C hp.own_entries i y v h1 h2
  have hv : x.input.own.val[i]'(by simpa using hi') = v := by
    have := List.getElem?_eq_some_iff.1 h2; exact this.2
  refine ⟨y.axioms.val, ?_⟩
  simp only [List.get_eq_getElem, deref_val]
  rw [← he, hv]
  show declOf v.full y.names.val y.axioms.val = _
  rw [ok.read.names, ok.entry, DeclForm.names_entry]

theorem axiomsOK_holds (C : Correct H W) (hp : Passed H h₀ x.journal x.input) (w : Msg) :
    Check.axiomsOK.holds (params H W) w (x.read H W) := by
  intro d hd
  obtain ⟨k, y, w, hy, hw, ok, rfl⟩ := read_user C hp hd
  obtain ⟨h1, h2, h3⟩ := axioms_ok_ok C hp.axioms_ok k y w hy hw
  have hu := user_kinds_ok C hp.user_kinds w (List.mem_of_getElem? hw)
  have hrefs : ∀ n, n ∈ (declOf w.full y.names.val y.axioms.val : Decl (syn N E T)).refs ↔
      n ∈ w.refs.val := by
    intro n
    rw [ok.refs]
    simp only [Decl.refs, declOf, List.mem_append]
    exact ⟨fun h ↦ h.elim (fun h ↦ DeclForm.refs_header _ h) id, .inr⟩
  have hax : (declOf w.full y.names.val y.axioms.val : Decl (syn N E T)).isAxiom = false := hu.1
  refine ⟨fun a ha ↦ ?_, h1, fun a ha ↦ ?_, fun n hn ↦ ?_⟩
  · simp only [axiomsOf, hax, Bool.false_eq_true, ite_false, List.nil_append, List.mem_flatMap] at ha
    obtain ⟨n, hn, ha⟩ := ha
    obtain ⟨z, hz, hnz, hsub⟩ := h2 n ((hrefs n).1 hn)
    rw [resolve_item C hp (List.mem_of_mem_take hz) hnz] at ha
    exact hsub a ha
  · obtain ⟨z, hz, haz, n, hn, hnz⟩ := h3 a ha
    simp only [axiomsOf, hax, Bool.false_eq_true, ite_false, List.nil_append, List.mem_flatMap]
    refine ⟨n, (hrefs n).2 hn, ?_⟩
    rw [resolve_item C hp (List.mem_of_mem_take hz) hnz]
    exact haz
  · obtain ⟨z, hz, hnz, -⟩ := h2 n ((hrefs n).1 hn)
    rw [resolve_item C hp (List.mem_of_mem_take hz) hnz]; rfl

theorem exportsIn_holds (C : Correct H W) (hp : Passed H h₀ x.journal x.input) (w : Msg) :
    Check.exportsIn.holds (params H W) w (x.read H W) := by
  intro n hn
  obtain ⟨⟨y, hy, hny⟩, p, hp', z, hz, hnz⟩ := exports_in_ok C hp.exports_in n hn
  refine ⟨?_, itemEntry z, ?_, ?_⟩
  · have hy : y ∈ x.ownItems := by
      rwa [RunInput.ownItems, RunInput.poolItems, List.drop_drop]
    have hm : (itemEntry y : Entry (syn N E T)) ∈ (x.read H W).user.map meaning := by
      rw [read_own C hp]; exact List.mem_map_of_mem hy
    obtain ⟨d, hd, he⟩ := List.mem_map.1 hm
    refine ⟨d, hd, ?_⟩
    have : n ∈ (itemEntry y : Entry (syn N E T)).names := by
      rwa [itemEntry_names (item_ok C hp (List.mem_of_mem_drop ‹_›)).key]
    rw [← he] at this; exact this
  · rw [read_iface]; exact List.mem_map_of_mem (iface_item C hp hp' hz).1
  · rwa [itemEntry_names (item_ok C hp (List.mem_of_getElem? hz)).key]

theorem ifaceCone_holds (C : Correct H W) (hp : Passed H h₀ x.journal x.input) (w : Msg) :
    Check.ifaceCone.holds (params H W) w (x.read H W) := by
  obtain ⟨h1, h2⟩ := iface_cone_ok C hp.iface_cone
  have key : ∀ (k : ℕ) (i : Usize), x.input.cone.val[k]? = some i → ∀ p z,
      x.input.iface.val[i.val]? = some p → x.input.items.val[p.val]? = some z →
      InCone (x.read H W).pool (x.read H W).exports (itemEntry z) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro i hi p z hp1 hz1
      obtain ⟨p', z', hp2, hz2, n, hn, hor⟩ := h1 k i hi
      rw [hp1, Option.some.injEq] at hp2; subst hp2
      rw [hz1, Option.some.injEq] at hz2; subst hz2
      obtain ⟨-, hpool, hr⟩ := iface_item C hp (List.mem_of_getElem? hp1) hz1
      have hm : (itemEntry z : Entry (syn N E T)) ∈ (x.read H W).pool := by
        rw [read_pool C hp]; exact List.mem_map_of_mem hpool
      have hn : n ∈ (itemEntry z : Entry (syn N E T)).names := by rwa [itemEntry_names hr.key]
      rcases hor with h | ⟨b, hb, p', z', hp', hz', hnr⟩
      · exact .root hm ⟨n, hn, h⟩
      · obtain ⟨j, hj, hbj⟩ := List.mem_take_iff_getElem.1 hb
        refine .step (ih j (by omega) b 
          (by rw [← hbj]; exact List.getElem?_eq_getElem (l := x.input.cone.val) (by omega)) p' z' hp' hz') hm ⟨n, hn, ?_⟩
        exact (iface_item C hp (List.mem_of_getElem? hp') hz').2.2.mem_refs hnr
  intro e he
  rw [read_iface] at he
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 he
  obtain ⟨p, hpm, hz⟩ := List.mem_filterMap.1 hz
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hpm
  obtain ⟨c, hc, rfl⟩ := h2 i (List.getElem?_eq_some_iff.1 hi).1
  obtain ⟨k, hk⟩ := List.getElem?_of_mem hc
  exact key k c hk p z hi hz

/-- A name that an interface entry mentions: another interface entry's, or an environment
item's. -/
theorem cone_name (C : Correct H W) (hp : Passed H h₀ x.journal x.input)
    {e : Entry (syn N E T)} (he : e ∈ (x.read H W).iface) {n : N} (hn : n ∈ e.refs) :
    (∃ e' ∈ (x.read H W).iface, n ∈ e'.names) ∨ ∃ y ∈ x.envItems, n ∈ y.names.val := by
  rw [read_iface] at he ⊢
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 he
  obtain ⟨p, hpm, hz⟩ := List.mem_filterMap.1 hz
  obtain ⟨z', hz', h⟩ := cone_closed_ok C hp.cone_closed p hpm
  rw [hz, Option.some.injEq] at hz'; subst hz'
  rcases h n (itemEntry_refs (iface_item C hp hpm hz).2.2.refs hn) with ⟨p', hp', y, hy, hny⟩ | h
  · refine .inl ⟨_, List.mem_map_of_mem (iface_item C hp hp' hy).1, ?_⟩
    rwa [itemEntry_names (iface_item C hp hp' hy).2.2.key]
  · exact .inr h

theorem env_not_pool (C : Correct H W) (hp : Passed H h₀ x.journal x.input) {y : data.Item N T}
    (hy : y ∈ x.envItems) {n : N} (hn : n ∈ y.names.val) : n ∉ (x.read H W).names := by
  rw [read_names C hp]
  have hu := names_unique_ok C hp.names_unique
  rw [← List.take_append_drop x.input.env_proofs.val.length x.input.items.val, List.flatMap_append,
    List.nodup_append] at hu
  exact fun h ↦ hu.2.2 n (List.mem_flatMap.2 ⟨y, hy, hn⟩) n h rfl

/-- **Every check of layer 2 holds.** -/
theorem checks_read (C : Correct H W) (hp : Passed H h₀ x.journal x.input) {w : Msg}
    (hs : Says H W h₀ w) (c : Check) : c.holds (params H W) w (x.read H W) := by
  have deps : ∀ {q : Journal → Prop}, (∀ d ∈ x.input.deps.val, q (W.journal d)) →
      ∀ d ∈ (x.read H W).deps, q d := by
    intro q h d' hd'
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 (show d' ∈ x.input.deps.val.map W.journal from hd')
    exact h d hd
  cases c with
  | envOpened => exact envOpened_holds C hp w
  | envClosed => exact envClosed_holds C hp w
  | depReceipts =>
    refine deps fun d hd ↦ ?_
    have h := hs.receipt (dep_receipts_ok hp.dep_receipts d hd)
    rwa [deps_same_image_ok C hp.deps_same_image d hd] at h
  | depsSameImage => exact deps fun d hd ↦ congrArg W.image (deps_same_image_ok C hp.deps_same_image d hd)
  | depsSameEnv => exact deps fun d hd ↦ congrArg W.digest (deps_same_env_ok C hp.deps_same_env d hd)
  | depsPrivate => exact deps fun d hd ↦ deps_private_ok hp.deps_private d hd
  | openedOnRoot => exact openedOnRoot_holds C hp w
  | openedClosed => exact openedClosed_holds C hp
  | depsUsed => exact depsUsed_holds hp w
  | fresh => exact fresh_holds C hp w
  | notReserved =>
    intro d hd n hn hb
    obtain ⟨k, y, w, hy, hw, ok, rfl⟩ := read_user C hp hd
    have hn : n ∈ y.names.val := by
      rw [ok.read.key]; simpa [Decl.names, declOf, ok.entry, DeclForm.key_entry] using hn
    obtain ⟨b, hb, hnb⟩ := List.mem_flatMap.1 hb
    refine not_reserved_ok C hp.not_reserved y (List.mem_of_getElem? (i := k) ?_) n hn b hb hnb
    rw [List.getElem?_drop, hy]
  | namesUnique =>
    show ((x.read H W).envNames ++ (x.read H W).names).Nodup
    rw [read_envNames C hp, read_names C hp, ← List.flatMap_append]
    have := names_unique_ok C hp.names_unique
    rwa [← List.take_append_drop x.input.env_proofs.val.length x.input.items.val] at this
  | userKinds =>
    intro d hd
    obtain ⟨k, y, w, hy, hw, ok, rfl⟩ := read_user C hp hd
    exact user_kinds_ok C hp.user_kinds w (List.mem_of_getElem? hw)
  | kernelsAccept => exact kernelsAccept_holds C hp w
  | axiomsOK => exact axiomsOK_holds C hp w
  | exportsIn => exact exportsIn_holds C hp w
  | ifaceCone => exact ifaceCone_holds C hp w
  | coneClosed =>
    intro e he n hn hnn
    rcases cone_name C hp he hn with h | ⟨y, hy, hny⟩
    · exact h
    · exact absurd hnn (env_not_pool C hp hy hny)
  | coneEnv =>
    intro hg e he n hn hnn
    rcases cone_name C hp he hn with ⟨e', he', hne⟩ | ⟨y, hy, hny⟩
    · refine absurd ?_ hnn
      rw [read_iface] at he'
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 he'
      obtain ⟨p, hpm, hz⟩ := List.mem_filterMap.1 hz
      obtain ⟨-, hpool, hr⟩ := iface_item C hp hpm hz
      rw [read_names C hp]
      exact List.mem_flatMap.2 ⟨z, hpool, by rwa [itemEntry_names hr.key] at hne⟩
    · have h := (env_decl C hp hy).2.2.2 hg n hny
      exact fun h0 ↦ absurd (h.symm.trans h0) (by simp)
  | kernelsNonempty =>
    show (out (params H W) (x.read H W)).kernels ≠ []
    rw [out_read C hp]
    simpa [Ideal.journal] using hp.kernels_nonempty
  | depApprovals =>
    refine deps fun d hd hne ↦ ?_
    exact hs.approved ((dep_approvals_ok C hp.dep_approvals d hd).resolve_left fun h ↦
      hne (principal_inj.2 h))
  | finalApproval =>
    intro hpub
    rw [out_read C hp]
    exact hs.approved (final_approval_ok hp.final_approval hpub)

/-- **Layer 4's runs are layer 2's.** -/
theorem run_read (C : Correct H W) {Good : Image → Prop} {i : Image} {w j : Msg}
    (h : (coreGuest H W Good).Run i w x j) :
    (guest (params H W) Good).Run i w (x.read H W) j := by
  refine ⟨h.1, fun hg ↦ ?_⟩
  obtain ⟨hj, h₀, hs, hc⟩ := h.2 hg
  have hp := check_ok hc
  exact ⟨by rw [out_read C hp, hj], fun c _ ↦ checks_read C hp hs c⟩

end

end MarginCore
