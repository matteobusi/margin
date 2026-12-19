/-
# Link: layer 1's declarations are CE's

Layer 1 reads declarations through a syntax (`Syntax`), an entry (`meaning`), a
statement-only entry (`Entry.stmtOnly`) and the names they mention (`refs`). Here they
are CE's: a statement is a statement form, a body a full declaration, names are CE names
through an injection `ι`, and `declOf d A` is CE declaration `d` with axiom set `A`.

* `entry_link`: what a layer-1 entry stands for is `entry(d)`, the bytes a leaf commits;
* `stmtOnly_link`: a statement-only entry stands for `header(d)`, what a statement-only
  environment opening gives the kernels;
* `names_link`: the names it defines are `names(d)`;
* `refs_link`: the names it mentions are among `refs(d)`.

**Layer 1's notions in Lean.** Layer 1 states them for any syntax; for Lean they are:

* `Decl.safe`: not `unsafe` and not `partial`. Lean's kernel checks less of those (an
  `unsafe` definition may be recursive, so `unsafe def bad : False := bad` is accepted),
  and never lets a safe declaration mention one that is not.
* `Decl.isAxiom`: an axiom, or a statement form (a kernel takes both as axioms).
* `Decl.aux`: the other names of an inductive block: its types, constructors and
  recursors.
* `Params.Ax`: `propext`, `Quot.sound` and `Classical.choice`.
* `Params.builtins`: the declarations kernels compute on without reading them (for
  nanoda: `Nat.add`, `Quot.lift`, …).
* `Input.stmtOnly`: most of Mathlib is opened as statements only.
* `userKinds`: in Lean, the guest also refuses `Quot` and nested blocks in a module,
  which layer 1 does not have.
* `EnvsCorrect.holds`: every Lean environment has `sorryAx`, which states `False`; it is
  not an allowed axiom.
* `Kernel`: checkers that are not kernels of an image, such as Lean's C++ kernel, are
  named in `checked_by` and `env_require`.
-/
module

public import MarginModel.Formats.Hash
public import MarginModel.Protocol

@[expose] public section

namespace MarginModel.Link

open MarginModel Formats

variable {N E D : Type} [DeclForm N E D] [DecidableEq D]

/-- Layer 1's syntax for CE: a statement is a statement form, a body a full declaration;
each is read for the names it mentions, `refs`, through `ι`. -/
abbrev ceSyntax (D : Type) [DeclForm N E D] [DecidableEq D] (ι : N → ℕ) : Syntax where
  Name := ℕ
  nameHash := Hash.mk
  Stmt := D
  Term := D
  stmtConsts s := (DeclForm.refs s).map ι
  consts d := (DeclForm.refs d).map ι
  decStmt := inferInstanceAs (DecidableEq D)
  decTerm := inferInstanceAs (DecidableEq D)

variable (ι : N → ℕ)

/-- CE declaration `d`, with axiom set `A`, as a layer-1 declaration. -/
def declOf (d : D) (A : List N) : Decl (ceSyntax D ι) where
  name := ι (key d)
  aux := ((DeclForm.names d).drop 1).map ι
  stmt := header d
  body := d
  isThm := DeclForm.kind d == .thm
  isAxiom := DeclForm.assumed d
  safe := DeclForm.safe d
  axioms := A.map ι

/-- The CE declaration a layer-1 entry stands for: its body if it has one, else its
statement. -/
def entryDecl (e : Entry (ceSyntax D ι)) : D := e.body.getD e.stmt

variable {ι}

/-- **A layer-1 entry is `entry(d)`**: a theorem's statement form, an axiom or statement
form itself, anything else in full. -/
theorem entry_link (d : D) (A : List N) : entryDecl ι (meaning (declOf ι d A)) = entry d := by
  rw [DeclForm.entry_thm]
  by_cases ht : DeclForm.kind d = .thm
  · simp [entryDecl, meaning, declOf, ht]
  · by_cases ha : DeclForm.assumed d = true
    · simp only [entryDecl, meaning, declOf, ht, ha, ite_false]
      simp
      rcases DeclForm.assumed_kind d ha with hk | hs
      · exact DeclForm.header_other d hk
      · exact (DeclForm.stmt_fixed d hs).1
    · simp [entryDecl, meaning, declOf, ht, ha]

/-- **A statement-only entry is `header(d)`.** -/
theorem stmtOnly_link (d : D) (A : List N) :
    entryDecl ι (meaning (declOf ι d A)).stmtOnly = header d := by
  simp [entryDecl, Entry.stmtOnly, meaning, declOf]

/-- **The names are `names(d)`**, for a declaration that defines a name (one that
defines none, a block with no types, is refused). -/
theorem names_link (d : D) (A : List N) (hne : DeclForm.names d ≠ []) :
    (declOf ι d A).names = (DeclForm.names d).map ι := by
  have h := (DeclForm.names_key d).resolve_left hne
  rw [h]; simp [Decl.names, declOf]

/-- **The names an entry mentions are among `refs(d)`.** -/
theorem refs_link (d : D) (A : List N) :
    ∀ n ∈ (meaning (declOf ι d A)).refs, n ∈ (DeclForm.refs d).map ι := by
  intro n hn
  have hsub : (meaning (declOf ι d A)).refs ⊆
      (DeclForm.refs (header d)).map ι ++ (DeclForm.refs d).map ι := by
    unfold Entry.refs
    cases h : (meaning (declOf ι d A)).body with
    | none => simp [meaning, declOf]
    | some b =>
      have : b = d := by
        cases hb : ((declOf ι d A).isThm || (declOf ι d A).isAxiom) <;>
          simp [meaning, hb] at h
        exact h.symm.trans rfl
      subst this
      simp [meaning, declOf]
  rcases List.mem_append.1 (hsub hn) with hn | hn
  · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hn
    exact List.mem_map_of_mem (DeclForm.refs_header d hm)
  · exact hn

end MarginModel.Link
