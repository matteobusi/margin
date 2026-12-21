/- Proofs: meanings, interface leaves and openings. -/
module

public import MarginModel.Spec.Meaning

@[expose] public section

namespace MarginModel

variable {σ : Syntax}

@[simp] theorem meaning_name (d : Decl σ) : (meaning d).name = d.name := rfl
@[simp] theorem meaning_names (d : Decl σ) : (meaning d).names = d.names := rfl
@[simp] theorem meaning_stmt (d : Decl σ) : (meaning d).stmt = d.stmt := rfl
@[simp] theorem meaning_isThm (d : Decl σ) : (meaning d).isThm = d.isThm := rfl
@[simp] theorem meaning_axioms (d : Decl σ) : (meaning d).axioms = d.axioms := rfl

@[simp] theorem names_nil : names ([] : List (Entry σ)) = [] := rfl
@[simp] theorem names_cons (e : Entry σ) (E : List (Entry σ)) :
    names (e :: E) = e.names ++ names E := rfl
@[simp] theorem names_append (E F : List (Entry σ)) : names (E ++ F) = names E ++ names F := by
  simp [names]
theorem mem_names {E : List (Entry σ)} {n : σ.Name} : n ∈ names E ↔ ∃ x ∈ E, n ∈ x.names := by
  simp [names]

/-- Theorems carry no proof in their meaning. -/
theorem meaning_thm {d : Decl σ} (h : d.isThm = true) : (meaning d).body = none := by
  simp [meaning, h]

/-- A private leaf on the root of a run's interface is an entry of a private interface. -/
theorem priv_on_root {P : Params σ} {inp : Input P} {e : Entry σ} {r : Hash} {p : P.C.Proof}
    (h : P.C.verify (out P inp).iface (.priv r e) p = true) :
    inp.isPublic = false ∧ e ∈ inp.iface := by
  have := P.C.verify_sound h
  unfold ifaceLeaves at this
  split at this
  · simp at this
  · rename_i hp
    obtain ⟨k, hk, he⟩ := List.mem_mapIdx.1 this
    cases he
    exact ⟨by simpa using hp, List.getElem_mem _⟩

/-- The leaves committed to the interface root of a public run are its interface. -/
theorem shown_exact {P : Params σ} {inp : Input P} (hpub : inp.isPublic = true)
    {shown : List (Entry σ)} (h : P.C.commit (shown.map .pub) = (out P inp).iface) :
    shown = inp.iface := by
  have h' : (out P inp).iface = P.C.commit (inp.iface.map .pub) := by
    simp [out, ifaceLeaves, hpub]
  have := P.C.commit_inj (h.trans h')
  exact List.map_injective_iff.2 (fun _ _ h ↦ Leaf.pub.inj h) this

end MarginModel
