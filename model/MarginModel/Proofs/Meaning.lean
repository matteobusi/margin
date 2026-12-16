/- Proofs: the published leaves of a final run, and what they mean. -/
import MarginModel.Proofs.Tree
import Mathlib.Data.Finset.Card

namespace MarginModel

variable {σ : Syntax}

variable {P : Params σ}

/-! ### Looking up names -/

theorem find_name_of_nodup {S : List (Entry σ)} (hS : (names S).Nodup) {x : Entry σ} (hx : x ∈ S) :
    S.find? (·.name == x.name) = some x := by
  induction S with
  | nil => simp at hx
  | cons y S ih =>
    simp only [names, List.map_cons, List.nodup_cons] at hS
    rcases List.mem_cons.1 hx with rfl | hx
    · simp
    · have hne : y.name ≠ x.name := fun h ↦ hS.1 (h ▸ List.mem_map_of_mem hx)
      simp [hne, ih hS.2 hx]

theorem find_name_mem {S : List (Entry σ)} {n : ℕ} {y : Entry σ} (h : S.find? (·.name == n) = some y) :
    y ∈ S ∧ y.name = n :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

/-! ### The final run -/

/-- Everything the kernels know: the environment declarations, then the run's. -/
theorem scope_eq (inp : Input σ) : inp.context ++ inp.user.map meaning =
    inp.envOpened.map inp.envEntry ++ inp.pool.map meaning := by
  simp [Input.context, Input.pool, List.map_append, List.map_map, Function.comp_def]

theorem names_pool (inp : Input σ) : names (inp.pool.map meaning) = inp.names := by
  simp [names, Input.names, List.map_map, Function.comp_def]

/-- The leaves a verifier accepted are exactly the entries of the final run's interface. -/
theorem shown_exact {inp : Input σ} (hpub : inp.isPublic = true) {shown : List (Shown σ)}
    (hall : shown.length = (out P inp).size) (hdist : (shown.map (·.1.name)).Nodup)
    (hroot : ∀ e ∈ shown, P.H.climb e.2 (P.H.leaf (.pub e.1)) = (out P inp).iface) :
    (∀ e ∈ shown, ∃ q ∈ inp.iface, e.1 = meaning q) ∧
    (∀ q ∈ inp.iface, ∃ e ∈ shown, e.1 = meaning q) := by
  classical
  have hsound : ∀ e ∈ shown, ∃ q ∈ inp.iface, e.1 = meaning q :=
    fun e he ↦ pub_on_root hpub (hroot e he)
  refine ⟨hsound, ?_⟩
  let E := shown.map (·.1)
  let F := inp.iface.map meaning
  have hE : E.Nodup := List.Nodup.of_map Entry.name (by simpa [E, List.map_map, Function.comp_def] using hdist)
  have hsub : E.toFinset ⊆ F.toFinset := by
    intro x hx
    simp only [E, List.mem_toFinset, List.mem_map] at hx
    obtain ⟨e, he, rfl⟩ := hx
    obtain ⟨q, hq, h⟩ := hsound e he
    simp only [F, List.mem_toFinset]
    exact List.mem_map.2 ⟨q, hq, h.symm⟩
  have hcard : F.toFinset.card ≤ E.toFinset.card := by
    rw [List.toFinset_card_of_nodup hE]
    calc F.toFinset.card ≤ F.length := List.toFinset_card_le F
      _ = E.length := by simp [F, E, hall, out]
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  intro q hq
  have : meaning q ∈ E.toFinset :=
    heq ▸ (List.mem_toFinset.2 (List.mem_map.2 ⟨q, hq, rfl⟩))
  simp only [E, List.mem_toFinset, List.mem_map] at this
  obtain ⟨e, he, h⟩ := this
  exact ⟨e, he, h⟩

/-- A reader reads an environment name as the environment's declaration. -/
theorem readerMeaning_env {e n : ℕ} {d : Decl σ} (E : List (Entry σ)) (h : P.envDecl e n = some d) :
    readerMeaning P e E n = some (meaning d) := by
  simp only [readerMeaning, h]

/-- A reader reads another name as the entries `E` do. -/
theorem readerMeaning_other {e n : ℕ} (E : List (Entry σ)) (h : P.envDecl e n = none) :
    readerMeaning P e E n = resolve E n := by
  simp only [readerMeaning, h, resolve]

/-- What the kernels know has no name twice. -/
theorem scope_nodup {inp : Input σ} (h : WellScoped (inp.context ++ inp.user.map meaning)) :
    (names (inp.envOpened.map meaning ++ inp.pool.map meaning)).Nodup := by
  have := h.nodup
  rw [scope_eq] at this
  simpa [names, List.map_map, Function.comp_def] using this

/-- An environment name reads, in full, as the environment's declaration, if the run's
environment declarations are the environment's and none of its own is. -/
theorem fullMeaning_env {inp : Input σ} (hfr : ∀ d ∈ inp.pool, P.envDecl inp.env d.name = none)
    (henvd : ∀ d ∈ inp.envOpened, P.envDecl inp.env d.name = some d) {n : ℕ} {d : Decl σ}
    (h : P.envDecl inp.env n = some d) : inp.fullMeaning P n = some (meaning d) := by
  unfold Input.fullMeaning
  split
  · rename_i y hy
    obtain ⟨hyS, rfl⟩ := find_name_mem hy
    rcases List.mem_append.1 hyS with h' | h'
    · obtain ⟨d', hd', rfl⟩ := List.mem_map.1 h'
      rw [meaning_name, henvd d' hd'] at h
      cases h
      rfl
    · obtain ⟨d', hd', rfl⟩ := List.mem_map.1 h'
      rw [meaning_name, hfr d' hd'] at h
      cases h
  · simp [envMeaning, h]

/-- A declaration of the run reads, in full, as itself. -/
theorem fullMeaning_pool {inp : Input σ}
    (hnd : (names (inp.envOpened.map meaning ++ inp.pool.map meaning)).Nodup) {d : Decl σ}
    (hp : d ∈ inp.pool) : inp.fullMeaning P d.name = some (meaning d) := by
  have := find_name_of_nodup hnd (List.mem_append_right _ (List.mem_map_of_mem hp))
  simp only [Input.fullMeaning, resolve, meaning_name] at this ⊢
  rw [this]

/-- **The published leaves mean what the kernels checked**, if kernels resolve names
(A6), no declaration of the run is an environment declaration, and the environment is
closed. -/
theorem final_meaning {GoodEnv : ℕ → Prop} {inp : Input σ} {w : Msg}
    (hc : ∀ c : Check, c.Needed → c.holds P w inp)
    (hpub : inp.isPublic = true) {Sound : ℕ → Prop} (hres : KernelsResolve P Sound) {k : ℕ}
    (hk : k ∈ (out P inp).kernels) (hks : Sound k)
    (hfresh : ∀ d ∈ inp.pool, P.envDecl inp.env d.name = none)
    (hge : GoodEnv inp.env) (hcl : EnvsClosed P GoodEnv) {shown : List (Shown σ)}
    (hall : shown.length = (out P inp).size) (hdist : (shown.map (·.1.name)).Nodup)
    (hroot : ∀ e ∈ shown, P.H.climb e.2 (P.H.leaf (.pub e.1)) = (out P inp).iface) :
    SameMeaning P inp (shown.map (·.1)) := by
  obtain ⟨hsound, hcomplete⟩ := shown_exact hpub hall hdist hroot
  -- some kernel accepted the module, so everything the kernels know is well scoped
  have hscope := hres k _ _ hks (hc .kernelsAccept (by decide) k (mem_out_kernels hk).1)
    (context_scoped (hc .envClosed (by decide))
      (fun o ho ↦ (hc .openedOnRoot (by decide) o ho).1) (hc .openedClosed (by decide))
      (hc .namesUnique (by decide)))
  rw [scope_eq] at hscope
  set envE := inp.envOpened.map inp.envEntry
  set poolE := inp.pool.map meaning
  have hnodup := hscope.nodup
  have hK : ∀ n, inp.kernelMeaning n = (envE ++ poolE).find? (·.name == n) := by
    intro n; simp only [Input.kernelMeaning, resolve, scope_eq, envE, poolE]
  have hdistE : (names (shown.map (·.1))).Nodup := by
    simpa [names, List.map_map, Function.comp_def] using hdist
  have hifaceS : ∀ q ∈ inp.iface, meaning q ∈ envE ++ poolE := fun q hq ↦
    List.mem_append_right _ (List.mem_map_of_mem (hc .ifaceInPool (by decide) hq))
  have hKiface : ∀ q ∈ inp.iface, inp.kernelMeaning q.name = some (meaning q) :=
    fun q hq ↦ by rw [hK]; exact find_name_of_nodup hnodup (hifaceS q hq)
  have hFiface : ∀ q ∈ inp.iface, inp.fullMeaning P q.name = some (meaning q) :=
    fun q hq ↦ fullMeaning_pool (by have := hnodup; simpa [names, List.map_map,
      Function.comp_def, envE, poolE] using this) (hc .ifaceInPool (by decide) hq)
  have henvd := hc .envOpened (by decide)
  have hFenv : ∀ {n d}, P.envDecl inp.env n = some d → inp.fullMeaning P n = some (meaning d) :=
    fullMeaning_env hfresh henvd
  -- names the statements reach: interface names and environment names
  let Reach (n : ℕ) : Prop := (∃ q ∈ inp.iface, q.name = n) ∨ P.envDecl inp.env n ≠ none
  have hread : ∀ n, Reach n →
      readerMeaning P inp.env (shown.map (·.1)) n = inp.fullMeaning P n := by
    rintro n (⟨q, hq, rfl⟩ | hn)
    · obtain ⟨e, he, heq⟩ := hcomplete q hq
      rw [readerMeaning_other _ (hfresh q (hc .ifaceInPool (by decide) hq)), hFiface q hq,
        resolve, ← heq, show q.name = e.1.name by rw [heq]; rfl]
      exact find_name_of_nodup hdistE (List.mem_map_of_mem he)
    · obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 hn
      rw [hFenv hd, readerMeaning_env _ hd]
  -- what an interface entry mentions is reached
  have hrefs : ∀ q ∈ inp.iface, ∀ n ∈ (meaning q).refs, Reach n := by
    intro q hq n hn
    by_cases hin : n ∈ inp.names
    · exact .inl (hc .coneClosed (by decide) q hq n hn hin)
    · have := hscope.refs_prefix _ [] (by simp) _ (hifaceS q hq) n hn
      rw [names, List.map_append, List.mem_append] at this
      have hE := this.resolve_right (by rwa [← names, names_pool])
      simp only [envE, List.map_map, Function.comp_def, envEntry_name,
        List.mem_map] at hE
      obtain ⟨d, hd, rfl⟩ := hE
      exact .inr (by rw [hc .envOpened (by decide) d hd]; simp)
  have hreach : ∀ x ∈ shown.map (·.1), ∀ n,
      n = x.name ∨ DependsOn (inp.fullMeaning P) x n → Reach n := by
    intro x hx n hn
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    obtain ⟨q, hq, hxq⟩ := hsound e he
    rcases hn with rfl | hdep
    · exact .inl ⟨q, hq, by rw [hxq]; rfl⟩
    · induction hdep with
      | ref n hn => exact hrefs q hq n (hxq ▸ hn)
      | step m n y _ hy hn ih =>
        rcases ih with ⟨q', hq', rfl⟩ | hm
        · rw [hFiface q' hq'] at hy
          cases hy
          exact hrefs q' hq' n hn
        · obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 hm
          rw [hFenv hd] at hy
          cases hy
          exact .inr (hcl _ _ _ hge hd n hn)
  refine ⟨fun x hx ↦ ?_, fun x hx n hn ↦ hread n (hreach x hx n hn)⟩
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
  obtain ⟨q, hq, h⟩ := hsound e he
  rw [h]; exact hKiface q hq

end MarginModel
