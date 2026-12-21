/-
# Link: layer 2's environment is the bytes'

Layer 2 knows an environment only through `envDecl e n`, the declaration that defines `n`.
Here it is read off an environment's bytes: its declarations `E`, each with its axiom
set, committed by the declaration tree (`envDeclLeaf`), and its name tree, the pairs
`(name_hash(n), name_hash(key d))` of the names it defines, sorted (A6).

* `envOpening_link`: an environment opening that verifies against the declaration tree
  gives the kernels a declaration of `E` (or its header), with its axiom set and its
  names, unless the inputs of the tree and the opening collide;
* `envDecl_link`: so it is the declaration layer 2's `envOpened` requires;
* `fresh_link`: an absence proof against the name tree shows `envDecl = none`, layer 2's
  `fresh`, unless the inputs of the tree and the proof collide.
-/
module

public import MarginModel.Concrete.Formats.Paths
public import MarginModel.Concrete.Link.Decl

@[expose] public section

namespace MarginModel.Link

open MarginModel Formats

set_option linter.unusedSectionVars false

variable {sha : Bytes → Digest} {N E D : Type} [Codec N] [Codec D] [DeclForm N E D]
  [DecidableEq D] {ι : N → ℕ}

/-- The declaration-tree leaves of environment `E`. -/
def declLeaves (sha : Bytes → Digest) (E : List (D × List N)) : List Digest :=
  E.map fun p ↦ envDeclLeaf sha p.1 p.2

/-- Layer 2's `envDecl` for environment `E`: the first declaration that defines `n`. -/
def envDeclOf (ι : N → ℕ) (E : List (D × List N)) (n : ℕ) :
    Option (Decl (ceSyntax D ι)) :=
  (E.find? fun p ↦ n ∈ (DeclForm.names p.1).map ι).map fun p ↦ declOf ι p.1 p.2

variable (sha) in
/-- The inputs of `E`'s declaration tree: its leaves' and its nodes'. -/
def declTreeInputs (E : List (D × List N)) : Set Bytes :=
  {x | ∃ p ∈ E, x ∈ envDeclInputs sha p.1 p.2} ∪ levelInputs sha (declLeaves sha E)

/-- **Environment openings are the environment's:** an opening whose path verifies against
`E`'s declaration tree gives the kernels a declaration of `E` or its header, with its
axiom set and its names, unless the inputs of the tree, the opening and its path collide. -/
theorem envOpening_link {E : List (D × List N)} {o : EnvOpening N D}
    (hv : o.path.verifies sha (root sha (declLeaves sha E)) E.length (o.leaf sha)) :
    (∃ p ∈ E, (o.given = p.1 ∨ o.given = header p.1) ∧ o.axioms = p.2 ∧
      o.names = DeclForm.names p.1) ∨ CollisionIn sha (declTreeInputs sha E ∪ o.inputs sha ∪
        o.path.inputs sha E.length (o.leaf sha)) := by
  rcases AuditPath.verifies_sound (l := declLeaves sha E) (by simpa [declLeaves] using hv)
    with h | h
  · simp only [declLeaves, List.getElem?_map] at h
    obtain ⟨p, hp, hl⟩ := Option.map_eq_some_iff.mp h
    rcases envOpening_sound hl.symm with h' | h'
    · exact .inl ⟨p, List.mem_of_getElem? hp, h'⟩
    · refine .inr (h'.mono fun z hz ↦ ?_)
      rcases hz with hz | hz
      · exact .inl (.inr hz)
      · exact .inl (.inl (.inl ⟨p, List.mem_of_getElem? hp, hz⟩))
  · refine .inr (h.mono fun z hz ↦ ?_)
    rcases hz with hz | hz
    · exact .inl (.inl (.inr (by simpa [declLeaves] using hz)))
    · exact .inr (by simpa [declLeaves] using hz)

/-- **The opened declaration is the one layer 2's `envOpened` names:** if no two
declarations of `E` define the same name (A6), each name of `d` resolves to `d`. -/
theorem envDecl_link {E : List (D × List N)}
    (hu : (E.flatMap fun p ↦ (DeclForm.names p.1).map ι).Nodup) {d : D} {A : List N}
    (hd : (d, A) ∈ E) : ∀ n ∈ (DeclForm.names d).map ι, envDeclOf ι E n = some (declOf ι d A) := by
  induction E with
  | nil => cases hd
  | cons q E ih =>
    intro n hn
    simp only [List.flatMap_cons, List.nodup_append] at hu
    rcases List.mem_cons.1 hd with rfl | hd
    · simp only [envDeclOf]
      rw [List.find?_cons_of_pos (by simpa using hn)]
      rfl
    · have hq : ¬ n ∈ (DeclForm.names q.1).map ι := fun hq ↦
        hu.2.2 _ hq _ (List.mem_flatMap.2 ⟨_, hd, hn⟩) rfl
      have := ih hu.2.1 hd n hn
      simp only [envDeclOf] at this ⊢
      rw [List.find?_cons_of_neg (by simpa using hq)]
      exact this

/-- **Absence proofs show freshness:** if `E`'s name tree lists every name `E` defines
(A6: sorted, exactly its names) and `ι` is injective, an absence proof of `n` against it
shows layer 2's `envDecl` is `none` for `n`, unless the inputs of the name tree and of
the proof collide. -/
theorem fresh_link {E : List (D × List N)} {ls : List (Digest × Digest)}
    (hs : (ls.map Prod.fst).Pairwise Digest.lt)
    (hall : ∀ p ∈ E, ∀ m ∈ DeclForm.names p.1, ∃ x ∈ ls, x.1 = nameHash sha m)
    (hι : Function.Injective ι) {n : N} {lo hi : Option NameLeaf}
    (ha : Absent sha (root sha (ls.map (nameLeafHash sha))) ls.length (nameHash sha n) lo hi) :
    envDeclOf ι E (ι n) = none ∨
      CollisionIn sha (nameTreeInputs sha ls ∪ absentInputs sha ls.length lo hi) := by
  rcases absent_sound hs ha with h | h
  · left
    simp only [envDeclOf, Option.map_eq_none_iff, List.find?_eq_none]
    intro p hp hn
    obtain ⟨m, hm, hmn⟩ := List.mem_map.1 (by simpa using hn)
    obtain ⟨x, hx, hx1⟩ := hall p hp m hm
    exact h x hx (by rw [hx1, hι hmn])
  · exact .inr h

end MarginModel.Link
