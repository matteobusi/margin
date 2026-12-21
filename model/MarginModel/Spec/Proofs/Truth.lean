/- Proofs: how a run reads names in full. -/
module

public import MarginModel.Spec.Proofs.Meaning

@[expose] public section

namespace MarginModel

variable {σ : Syntax}

variable {P : Params σ} {S : Semantics σ}

/-- An opened declaration is one of the run's. -/
theorem opened_pool {inp : Input P} {o : Opening P} (h : o ∈ inp.opened) : o.entry ∈ inp.pool :=
  List.mem_append_left _ (List.mem_map_of_mem h)

/-- The full reading completes the kernels': it adds the bodies of statement-only
environment openings. -/
theorem fullMeaning_completes {inp : Input P}
    (hnd : (names (inp.envOpened.map meaning ++ inp.pool)).Nodup)
    (hfr : ∀ x ∈ inp.pool, ∀ n ∈ x.names, P.envDecl inp.env n = none)
    (henvd : ∀ d ∈ inp.envOpened, ∀ n ∈ d.names, P.envDecl inp.env n = some d) :
    Completes inp.kernelMeaning (inp.fullMeaning P) := by
  intro n y hy
  rw [Input.kernelMeaning, scope_eq] at hy
  obtain ⟨hyS, hn⟩ := resolve_mem hy
  rcases List.mem_append.1 hyS with h | h
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 h
    rw [envEntry_names] at hn
    rw [fullMeaning_env hfr henvd (henvd d hd n hn)]
    unfold Input.envEntry
    split
    · exact .inr ⟨_, rfl, rfl⟩
    · exact .inl rfl
  · exact .inl (fullMeaning_pool hnd h hn)

end MarginModel
