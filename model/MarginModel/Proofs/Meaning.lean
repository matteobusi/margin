/- Proofs: the published leaves of a final run, and what they mean. -/
import MarginModel.Proofs.Tree
import Mathlib.Data.Finset.Card

namespace MarginModel

variable {P : Params}

/-! ### Well-scoped lists -/

theorem WellScoped.nodup {E : List Entry} (h : WellScoped E) : (names E).Nodup := by
  induction h with
  | nil => simp [names]
  | snoc E e _ hn _ ih =>
    simp only [names, List.map_append, List.map_cons, List.map_nil] at *
    rw [← List.concat_eq_append]
    exact ih.concat hn

/-- In a well-scoped list, an entry of a prefix mentions only names of that prefix. -/
theorem WellScoped.refs_prefix {E : List Entry} (h : WellScoped E) :
    ∀ A B, E = A ++ B → ∀ y ∈ A, ∀ n ∈ y.refs, n ∈ names A := by
  induction h with
  | nil => intro A B hAB y hy; simp [List.nil_eq_append_iff.1 hAB |>.1] at hy
  | snoc E e _ _ href ih =>
    intro A B hAB y hy n hn
    rcases List.eq_nil_or_concat B with rfl | ⟨B', e', rfl⟩
    · simp only [List.append_nil] at hAB
      subst hAB
      simp only [List.mem_append, List.mem_singleton] at hy
      simp only [names, List.map_append, List.mem_append, List.map_cons, List.map_nil,
        List.mem_singleton]
      rcases hy with hy | rfl
      · exact .inl (ih E [] (by simp) y hy n hn)
      · rcases href n hn with h | h
        · exact .inr h
        · exact .inl h
    · rw [List.concat_eq_append, ← List.append_assoc] at hAB
      have := List.append_inj' hAB rfl
      exact ih A B' this.1 y hy n hn

/-! ### Looking up names -/

theorem find_name_of_nodup {S : List Entry} (hS : (names S).Nodup) {x : Entry} (hx : x ∈ S) :
    S.find? (·.name == x.name) = some x := by
  induction S with
  | nil => simp at hx
  | cons y S ih =>
    simp only [names, List.map_cons, List.nodup_cons] at hS
    rcases List.mem_cons.1 hx with rfl | hx
    · simp
    · have hne : y.name ≠ x.name := fun h ↦ hS.1 (h ▸ List.mem_map_of_mem hx)
      simp [hne, ih hS.2 hx]

theorem find_name_mem {S : List Entry} {n : ℕ} {y : Entry} (h : S.find? (·.name == n) = some y) :
    y ∈ S ∧ y.name = n :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

/-! ### The final run -/

/-- Everything the kernels know: the environment declarations, then the run's. -/
theorem scope_eq (inp : Input) : inp.context ++ inp.user.map (meaning true) =
    inp.envOpened.map (meaning true) ++ inp.pool.map (fun p ↦ meaning p.2 p.1) := by
  simp [Input.context, Input.pool, List.map_append, List.map_map, Function.comp_def]

theorem names_pool (inp : Input) : names (inp.pool.map (fun p ↦ meaning p.2 p.1)) = inp.names := by
  simp [names, Input.names, List.map_map, Function.comp_def]

/-- If definitions are opened in full, the run has the body of every definition it
declares. -/
theorem pool_full {inp : Input} (h : inp.openedDefsFull) {d : Decl} {f : Bool}
    (hp : (d, f) ∈ inp.pool) (hd : d.isThm = false) : f = true := by
  simp only [Input.pool, List.mem_append, List.mem_map, Prod.mk.injEq] at hp
  rcases hp with ⟨o, ho, rfl, rfl⟩ | ⟨_, _, -, rfl⟩
  · exact h o ho hd
  · rfl

/-- So each of its declarations means, to the run, what it means in full. -/
theorem pool_meaning {inp : Input} (h : inp.openedDefsFull) {d : Decl} {f : Bool}
    (hp : (d, f) ∈ inp.pool) : meaning f d = meaning true d := by
  cases hd : d.isThm
  · rw [pool_full h hp hd]
  · simp [meaning, hd]

/-- The leaves a verifier accepted are exactly the entries of the final run's interface. -/
theorem shown_exact {inp : Input} (hpub : inp.isPublic = true) {shown : List Shown}
    (hall : shown.length = (out P inp).size) (hdist : (shown.map (·.1.name)).Nodup)
    (hroot : ∀ e ∈ shown, P.H.climb e.2 (P.H.leaf (.pub e.1)) = (out P inp).iface) :
    (∀ e ∈ shown, ∃ q ∈ inp.iface, e.1 = meaning q.2 q.1) ∧
    (∀ q ∈ inp.iface, ∃ e ∈ shown, e.1 = meaning q.2 q.1) := by
  classical
  have hsound : ∀ e ∈ shown, ∃ q ∈ inp.iface, e.1 = meaning q.2 q.1 :=
    fun e he ↦ pub_on_root hpub (hroot e he)
  refine ⟨hsound, ?_⟩
  let E := shown.map (·.1)
  let F := inp.iface.map (fun q ↦ meaning q.2 q.1)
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
  have : meaning q.2 q.1 ∈ E.toFinset :=
    heq ▸ (List.mem_toFinset.2 (List.mem_map.2 ⟨q, hq, rfl⟩))
  simp only [E, List.mem_toFinset, List.mem_map] at this
  obtain ⟨e, he, h⟩ := this
  exact ⟨e, he, h⟩

/-- **The published leaves mean what the kernels checked**, if kernels resolve names
(A6). -/
theorem final_meaning {inp : Input} {w : Msg} (hc : ∀ c : Check, c.Needed → c.holds P w inp)
    (hpub : inp.isPublic = true) (hres : KernelsResolve P) {shown : List Shown}
    (hall : shown.length = (out P inp).size) (hdist : (shown.map (·.1.name)).Nodup)
    (hroot : ∀ e ∈ shown, P.H.climb e.2 (P.H.leaf (.pub e.1)) = (out P inp).iface) :
    SameMeaning P inp (shown.map (·.1)) := by
  obtain ⟨hsound, hcomplete⟩ := shown_exact hpub hall hdist hroot
  -- some kernel accepted the module, so everything the kernels know is well scoped
  obtain ⟨k, hk⟩ := List.exists_mem_of_ne_nil _ (hc .kernelsNonempty (by decide))
  have hscope := hres k _ _ (hc .kernelsAccept (by decide) k (mem_out_kernels hk).1)
  rw [scope_eq] at hscope
  set envE := inp.envOpened.map (meaning true)
  set poolE := inp.pool.map (fun p ↦ meaning p.2 p.1)
  have hnodup := hscope.nodup
  have hK : ∀ n, inp.kernelMeaning n = (envE ++ poolE).find? (·.name == n) := by
    intro n; simp only [Input.kernelMeaning, resolve, scope_eq, envE, poolE]
  have hdistE : (names (shown.map (·.1))).Nodup := by
    simpa [names, List.map_map, Function.comp_def] using hdist
  have hifaceS : ∀ q ∈ inp.iface, meaning q.2 q.1 ∈ envE ++ poolE := fun q hq ↦
    List.mem_append_right _ (List.mem_map_of_mem (hc .ifaceInPool (by decide) hq))
  have hKiface : ∀ q ∈ inp.iface, inp.kernelMeaning q.1.name = some (meaning q.2 q.1) :=
    fun q hq ↦ by rw [hK]; exact find_name_of_nodup hnodup (hifaceS q hq)
  -- names the statements reach: interface names and environment names
  let Reach (n : ℕ) : Prop := (∃ q ∈ inp.iface, q.1.name = n) ∨ n ∈ names envE
  have hread : ∀ n, Reach n →
      readerMeaning P inp.env (shown.map (·.1)) n = inp.kernelMeaning n := by
    rintro n (⟨q, hq, rfl⟩ | hn)
    · have hnone := hc .noShadowing (by decide) hpub q hq
      obtain ⟨e, he, heq⟩ := hcomplete q hq
      simp only [readerMeaning, hnone, hKiface q hq]
      rw [← heq, show q.1.name = e.1.name by rw [heq]; rfl]
      exact find_name_of_nodup hdistE (List.mem_map_of_mem he)
    · simp only [names, List.mem_map] at hn
      obtain ⟨y, hy, rfl⟩ := hn
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hy
      have hed := hc .envOpened (by decide) d hd
      simp only [readerMeaning, meaning_name, hed, hK]
      exact (find_name_of_nodup hnodup (List.mem_append_left _ hy)).symm
  -- what an interface entry mentions is reached
  have hrefs : ∀ q ∈ inp.iface, ∀ n ∈ (meaning q.2 q.1).refs, Reach n := by
    intro q hq n hn
    by_cases hin : n ∈ inp.names
    · exact .inl (hc .coneClosed (by decide) q hq n hn hin)
    · have := hscope.refs_prefix _ [] (by simp) _ (hifaceS q hq) n hn
      rw [names, List.map_append, List.mem_append] at this
      refine .inr (this.resolve_right ?_)
      rwa [← names, names_pool]
  -- what an environment entry mentions is an environment name
  have henv : ∀ y ∈ envE, ∀ n ∈ y.refs, n ∈ names envE :=
    hscope.refs_prefix envE poolE rfl
  have hreach : ∀ x ∈ shown.map (·.1), ∀ n,
      n = x.name ∨ DependsOn inp.kernelMeaning x n → Reach n := by
    intro x hx n hn
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    obtain ⟨q, hq, hxq⟩ := hsound e he
    rcases hn with rfl | hdep
    · exact .inl ⟨q, hq, by rw [hxq]; rfl⟩
    · induction hdep with
      | ref n hn => exact hrefs q hq n (hxq ▸ hn)
      | step m n y _ hy hn ih =>
        rcases ih with ⟨q', hq', rfl⟩ | hm
        · rw [hKiface q' hq'] at hy
          cases hy
          exact hrefs q' hq' n hn
        · rw [hK] at hy
          obtain ⟨hyS, rfl⟩ := find_name_mem hy
          simp only [names, List.mem_map] at hm
          obtain ⟨y', hy', hname⟩ := hm
          have := find_name_of_nodup hnodup (List.mem_append_left poolE hy')
          rw [hname, hy] at this
          cases this
          exact .inr (henv _ hy' n hn)
  refine ⟨fun x hx ↦ ?_, fun x hx n hn ↦ hread n (hreach x hx n hn), fun x hx hthm ↦ ?_⟩
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    obtain ⟨q, hq, h⟩ := hsound e he
    rw [h]; exact hKiface q hq
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    obtain ⟨q, hq, h⟩ := hsound e he
    rw [h] at hthm ⊢
    rw [pool_meaning (hc .openedDefsFull (by decide)) (hc .ifaceInPool (by decide) hq)]
    exact meaning_def (by simpa using hthm)

end MarginModel
