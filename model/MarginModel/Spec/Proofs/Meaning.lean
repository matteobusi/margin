/- Proofs: the published leaves of a final run, and what they mean. -/
module

public import MarginModel.Spec.Proofs.Tree
public import Mathlib.Data.Finset.Card

@[expose] public section

namespace MarginModel

variable {σ : Syntax}

variable {P : Params σ}

/-! ### Looking up names -/

/-- In a list in which no name is defined twice, two entries that define the same name
are the same entry. -/
theorem eq_of_names {S : List (Entry σ)} (hS : (names S).Nodup) {x y : Entry σ} (hx : x ∈ S)
    (hy : y ∈ S) {n : σ.Name} (hnx : n ∈ x.names) (hny : n ∈ y.names) : x = y := by
  induction S with
  | nil => simp at hx
  | cons z S ih =>
    rw [names_cons, List.nodup_append] at hS
    obtain ⟨-, hS', hdisj⟩ := hS
    have hz : ∀ w ∈ S, n ∈ z.names → n ∈ w.names → False := fun w hw h1 h2 ↦
      hdisj n h1 n (mem_names.2 ⟨w, hw, h2⟩) rfl
    rcases List.mem_cons.1 hx with hx | hx <;> rcases List.mem_cons.1 hy with hy | hy
    · rw [hx, hy]
    · exact (hz y hy (hx ▸ hnx) hny).elim
    · exact (hz x hx (hy ▸ hny) hnx).elim
    · exact ih hS' hx hy

/-- Reading a name in a part `T` of a list `S` in which no name is defined twice. -/
theorem resolve_of_sub {S T : List (Entry σ)} (hS : (names S).Nodup) (hT : T ⊆ S) {x : Entry σ}
    (hx : x ∈ T) {n : σ.Name} (hn : n ∈ x.names) : resolve T n = some x := by
  unfold resolve
  cases h : T.find? (fun e ↦ decide (n ∈ e.names)) with
  | none => exact absurd (List.find?_eq_none.1 h x hx) (by simpa using hn)
  | some y =>
    have hy := List.mem_of_find?_eq_some h
    have hny : n ∈ y.names := by simpa using List.find?_some h
    rw [eq_of_names hS (hT hy) (hT hx) hny hn]

theorem resolve_of_mem {S : List (Entry σ)} (hS : (names S).Nodup) {x : Entry σ} (hx : x ∈ S)
    {n : σ.Name} (hn : n ∈ x.names) : resolve S n = some x :=
  resolve_of_sub hS (fun _ h ↦ h) hx hn

theorem resolve_mem {S : List (Entry σ)} {n : σ.Name} {y : Entry σ} (h : resolve S n = some y) :
    y ∈ S ∧ n ∈ y.names :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

/-! ### The final run -/

/-- Everything the kernels know: the environment declarations, then the run's. -/
theorem scope_eq (inp : Input P) : inp.context ++ inp.user.map meaning =
    inp.envOpened.map inp.envEntry ++ inp.pool := by
  simp [Input.context, Input.pool]

theorem names_envMeanings (inp : Input P) :
    names (inp.envOpened.map meaning) = inp.envNames := by
  simp [names, Input.envNames, List.flatMap_map]

/-- A reader reads an environment name as the environment's declaration. -/
theorem readerMeaning_env {e : Hash} {n : σ.Name} {d : Decl σ} (E : List (Entry σ)) (h : P.envDecl e n = some d) :
    readerMeaning P e E n = some (meaning d) := by
  simp only [readerMeaning, h]

/-- A reader reads another name as the entries `E` do. -/
theorem readerMeaning_other {e : Hash} {n : σ.Name} (E : List (Entry σ)) (h : P.envDecl e n = none) :
    readerMeaning P e E n = resolve E n := by
  simp only [readerMeaning, h]

/-- What the kernels know has no name twice. -/
theorem scope_nodup {inp : Input P} (h : WellScoped (inp.context ++ inp.user.map meaning)) :
    (names (inp.envOpened.map meaning ++ inp.pool)).Nodup := by
  have := h.nodup
  rw [scope_eq, names_append, names_envEntries] at this
  rwa [names_append, names_envMeanings]

/-- An environment name reads, in full, as the environment's declaration, if the run's
environment declarations are the environment's and none of its own is. -/
theorem fullMeaning_env {inp : Input P}
    (hfr : ∀ x ∈ inp.pool, ∀ n ∈ x.names, P.envDecl inp.env n = none)
    (henvd : ∀ d ∈ inp.envOpened, ∀ n ∈ d.names, P.envDecl inp.env n = some d) {n : σ.Name}
    {d : Decl σ} (h : P.envDecl inp.env n = some d) : inp.fullMeaning P n = some (meaning d) := by
  unfold Input.fullMeaning
  split
  · rename_i y hy
    obtain ⟨hyS, hn⟩ := resolve_mem hy
    rcases List.mem_append.1 hyS with h' | h'
    · obtain ⟨d', hd', rfl⟩ := List.mem_map.1 h'
      rw [henvd d' hd' n (by simpa using hn)] at h
      cases h
      rfl
    · rw [hfr y h' n hn] at h
      cases h
  · simp [envMeaning, h]

/-- A declaration of the run reads, in full, as itself. -/
theorem fullMeaning_pool {inp : Input P}
    (hnd : (names (inp.envOpened.map meaning ++ inp.pool)).Nodup) {x : Entry σ}
    (hp : x ∈ inp.pool) {n : σ.Name} (hn : n ∈ x.names) : inp.fullMeaning P n = some x := by
  have := resolve_of_mem hnd (List.mem_append_right _ hp) hn
  simp only [Input.fullMeaning, this]

/-- Entries mention only what their declaration mentions. -/
theorem meaning_refs {d : Decl σ} {n : σ.Name} (h : n ∈ (meaning d).refs) : n ∈ d.refs := by
  unfold Entry.refs at h
  unfold Decl.refs
  rw [List.mem_append] at h ⊢
  rcases h with h | h
  · exact .inl h
  · right
    by_cases hb : (d.isThm || d.isAxiom) = true
    · simp [meaning, hb] at h
    · simp only [meaning, hb] at h
      simpa using h

theorem full_nodup {inp : Input P} (h : (inp.envNames ++ inp.names).Nodup) :
    (names (inp.envOpened.map meaning ++ inp.pool)).Nodup := by
  rwa [names_append, names_envMeanings]

/-- What an interface entry mentions outside the environment is in the interface. -/
theorem iface_refs {inp : Input P} {w : Msg} (hc : ∀ c : Check, c.Needed → c.holds P w inp)
    (hge : P.GoodEnv inp.env) {x : Entry σ} (hx : x ∈ inp.iface) {n : σ.Name} (hn : n ∈ x.refs)
    (he : P.envDecl inp.env n = none) : ∃ x' ∈ inp.iface, n ∈ x'.names := by
  apply hc .coneClosed (by decide) x hx n hn
  have hpool : x ∈ inp.pool := (hc .ifaceCone (by decide) x hx).mem
  have henvd := fun d hd ↦ (hc .envOpened (by decide) d hd).2 hge
  have notEnv : n ∉ inp.envNames := by
    intro hE
    simp only [Input.envNames, List.mem_flatMap] at hE
    obtain ⟨d, hd, hnd⟩ := hE
    rw [henvd d hd n hnd] at he
    cases he
  show n ∈ names inp.pool
  simp only [Input.pool, List.mem_append, List.mem_map] at hpool
  rcases hpool with ⟨o, ho, rfl⟩ | ⟨d, hd, rfl⟩
  · obtain ⟨A, B, hAB⟩ := List.append_of_mem ho
    obtain ⟨hne, -⟩ := hc .openedOnRoot (by decide) o ho
    obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil _ hne
    rcases hc .openedClosed (by decide) A o B hAB s hs n hn with hE | hn' | ⟨o', ho', -, hn'⟩
    · exact absurd hE notEnv
    · exact mem_names.2 ⟨o.entry, List.mem_append_left _ (List.mem_map_of_mem ho), hn'⟩
    · exact mem_names.2 ⟨o'.entry, List.mem_append_left _ (List.mem_map_of_mem (by rw [hAB]; simp [ho'])), hn'⟩
  · have hres := (hc .axiomsOK (by decide) d hd).2.2.2 n (meaning_refs hn)
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hres
    obtain ⟨hyS, hny⟩ := resolve_mem hy
    rw [scope_eq] at hyS
    rcases List.mem_append.1 hyS with h' | h'
    · obtain ⟨d', hd', rfl⟩ := List.mem_map.1 h'
      refine absurd ?_ notEnv
      simp only [Input.envNames, List.mem_flatMap]
      exact ⟨d', hd', by rwa [envEntry_names] at hny⟩
    · exact mem_names.2 ⟨y, h', hny⟩

/-- **The published leaves mean what the kernels checked**, if no declaration of the run is
an environment declaration, and the environment is closed. -/
theorem final_meaning {inp : Input P} {w : Msg}
    (hc : ∀ c : Check, c.Needed → c.holds P w inp) (hpub : inp.isPublic = true)
    (hfresh : ∀ x ∈ inp.pool, ∀ n ∈ x.names, P.envDecl inp.env n = none)
    (hge : P.GoodEnv inp.env) (hcl : EnvsClosed P P.GoodEnv) {shown : List (Entry σ)}
    (hroot : P.C.commit (shown.map .pub) = (out P inp).iface) :
    SameMeaning P inp shown := by
  obtain rfl := shown_exact hpub hroot
  have hnu := hc .namesUnique (by decide)
  have hnodF := full_nodup hnu
  have hnodup : (names (inp.envOpened.map inp.envEntry ++ inp.pool)).Nodup := by
    rw [names_append, names_envEntries]
    exact hnu
  have hpool : inp.iface ⊆ inp.pool := fun x hx ↦ (hc .ifaceCone (by decide) x hx).mem
  have hKiface : ∀ x ∈ inp.iface, ∀ n ∈ x.names, inp.kernelMeaning n = some x := fun x hx n hn ↦ by
    rw [Input.kernelMeaning, scope_eq]
    exact resolve_of_mem hnodup (List.mem_append_right _ (hpool hx)) hn
  have hFiface : ∀ x ∈ inp.iface, ∀ n ∈ x.names, inp.fullMeaning P n = some x :=
    fun x hx n hn ↦ fullMeaning_pool hnodF (hpool hx) hn
  have henvd := fun d hd ↦ (hc .envOpened (by decide) d hd).2 hge
  have hFenv : ∀ {n d}, P.envDecl inp.env n = some d → inp.fullMeaning P n = some (meaning d) :=
    fullMeaning_env hfresh henvd
  -- names the statements reach: interface names and environment names
  let Reach (n : σ.Name) : Prop := (∃ x ∈ inp.iface, n ∈ x.names) ∨ P.envDecl inp.env n ≠ none
  have hread : ∀ n, Reach n → readerMeaning P inp.env inp.iface n = inp.fullMeaning P n := by
    rintro n (⟨x, hx, hn⟩ | hn)
    · rw [readerMeaning_other _ (hfresh x (hpool hx) n hn), hFiface x hx n hn]
      exact resolve_of_sub hnodF (fun y hy ↦ List.mem_append_right _ (hpool hy)) hx hn
    · obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 hn
      rw [hFenv hd, readerMeaning_env _ hd]
  -- what an interface entry mentions is reached
  have hrefs : ∀ x ∈ inp.iface, ∀ n ∈ x.refs, Reach n := by
    intro x hx n hn
    by_cases he : P.envDecl inp.env n = none
    · exact .inl (iface_refs hc hge hx hn he)
    · exact .inr he
  have hreach : ∀ x ∈ inp.iface, ∀ n,
      n ∈ x.names ∨ DependsOn (inp.fullMeaning P) x n → Reach n := by
    intro x hx n hn
    rcases hn with hn | hdep
    · exact .inl ⟨x, hx, hn⟩
    · induction hdep with
      | ref n hn => exact hrefs x hx n hn
      | step m n y _ hy hn ih =>
        rcases (ih : Reach m) with ⟨x', hx', hm⟩ | hm
        · rw [hFiface x' hx' m hm] at hy
          cases hy
          exact hrefs _ hx' n hn
        · obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 hm
          rw [hFenv hd] at hy
          cases hy
          exact .inr (hcl _ _ _ hge hd n hn)
  refine ⟨hKiface, fun x hx n hn ↦ ?_, fun x hx n hn ↦ hread n (hreach x hx n hn)⟩
  rw [hread n (hrefs x hx n hn)]
  rcases hrefs x hx n hn with ⟨x', hx', hn'⟩ | hn'
  · simp [hFiface x' hx' n hn']
  · obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 hn'
    simp [hFenv hd]

end MarginModel
