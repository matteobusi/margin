/- Proofs: well-scoped lists, and why a good run's context is well scoped. -/
import MarginModel.Proofs.Merkle
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.Induction

namespace MarginModel

variable {σ : Syntax}

/-! ### Well-scoped lists -/

theorem WellScoped.nodup {E : List (Entry σ)} (h : WellScoped E) : (names E).Nodup := by
  induction h with
  | nil => simp [names]
  | snoc E e _ hn _ ih =>
    simp only [names, List.map_append, List.map_cons, List.map_nil] at *
    rw [← List.concat_eq_append]
    exact ih.concat hn

/-- In a well-scoped list, an entry of a prefix mentions only names of that prefix. -/
theorem WellScoped.refs_prefix {E : List (Entry σ)} (h : WellScoped E) :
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

theorem InOrder.prefix {A B : List (Entry σ)} (h : InOrder (A ++ B)) : InOrder A := by
  intro A' e B' hA n hn
  exact h A' e (B' ++ B) (by simp [hA]) n hn

/-- Entries in order, followed by entries each mentioning only names before it. -/
theorem InOrder.append {A B : List (Entry σ)} (hA : InOrder A)
    (hB : ∀ X e Y, B = X ++ e :: Y → ∀ n ∈ e.refs, n = e.name ∨ n ∈ names A ∨ n ∈ names X) :
    InOrder (A ++ B) := by
  intro X e Y h n hn
  rcases List.append_eq_append_iff.1 h.symm with ⟨a', hA', hB'⟩ | ⟨c', hX, hB'⟩
  · rcases a' with _ | ⟨a0, a''⟩
    · simp only [List.append_nil] at hA'
      subst hA'
      rcases hB [] e Y (by simpa using hB'.symm) n hn with h | h | h
      · exact .inl h
      · exact .inr h
      · simp [names] at h
    · simp only [List.cons_append, List.cons.injEq] at hB'
      obtain ⟨rfl, -⟩ := hB'
      exact hA X e a'' hA' n hn
  · subst hX
    rcases hB c' e Y hB' n hn with h | h | h
    · exact .inl h
    · exact .inr (by simp [names] at h ⊢; exact .inl h)
    · exact .inr (by simp [names] at h ⊢; exact .inr h)

/-- Entries in order and with distinct names are well scoped. -/
theorem WellScoped.of_inOrder : ∀ {E : List (Entry σ)}, InOrder E → (names E).Nodup → WellScoped E
  | E, ho, hn => by
    induction E using List.reverseRecOn with
    | nil => exact .nil
    | append_singleton E e ih =>
      simp only [names, List.map_append, List.map_cons, List.map_nil, List.nodup_append,
        List.nodup_cons, List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_self,
        List.mem_singleton, true_and] at hn
      refine .snoc E e (ih ho.prefix hn.1) (fun h ↦ hn.2 _ h _ rfl rfl) ?_
      intro n hn'
      rcases ho E e [] rfl n hn' with h | h
      · exact .inl h
      · exact .inr h

/-- A well-scoped list is in order. -/
theorem InOrder.of_wellScoped {E : List (Entry σ)} (h : WellScoped E) : InOrder E := by
  induction h with
  | nil => intro A e B h; simp at h
  | snoc E e' _ _ href ih =>
    intro A e B hAB n hn
    rcases List.eq_nil_or_concat B with rfl | ⟨B', e'', rfl⟩
    · obtain ⟨rfl, h⟩ := List.append_inj' hAB rfl
      cases h
      rcases href n hn with h | h
      · exact .inl h
      · exact .inr h
    · rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc] at hAB
      obtain ⟨h1, -⟩ := List.append_inj' hAB rfl
      exact ih A e B' h1 n hn

@[simp] theorem envEntry_name (inp : Input σ) (d : Decl σ) : (inp.envEntry d).name = d.name := by
  unfold Input.envEntry; split <;> rfl

/-- **The context of a run that passes its checks is well scoped** (K1): environment
openings in order, dependency openings closed in order, and no name twice. -/
theorem context_scoped {inp : Input σ} (henv : InOrder (inp.envOpened.map inp.envEntry))
    (hroot : ∀ o ∈ inp.opened, o.sources ≠ []) (hcl : inp.openedClosed)
    (huniq : (inp.envNames ++ inp.names).Nodup) : WellScoped inp.context := by
  unfold Input.context
  refine .of_inOrder (henv.append ?_) ?_
  · intro X e Y h n hn
    obtain ⟨l1, l2, hop, rfl, h2⟩ := List.map_eq_append_iff.1 h
    obtain ⟨o, l3, rfl, rfl, -⟩ := List.map_eq_cons_iff.1 h2
    obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil _ (hroot o (by simp [hop]))
    rcases hcl l1 o l3 hop s hs n hn with h | h | ⟨o', ho', -, rfl⟩
    · exact .inr (.inl (by simpa [names, Input.envNames, List.map_map, Function.comp_def] using h))
    · exact .inl h
    · exact .inr (.inr (by simp only [names, List.map_map, List.mem_map]; exact ⟨o', ho', rfl⟩))
  · have : names (inp.envOpened.map inp.envEntry ++ inp.opened.map (fun o ↦ meaning o.decl)) ++
        inp.user.map (·.name) = inp.envNames ++ inp.names := by
      simp [names, Input.envNames, Input.names, Input.pool, List.map_map, Function.comp_def,
        envEntry_name]
    rw [← this] at huniq
    exact huniq.sublist (List.sublist_append_left _ _)

end MarginModel
