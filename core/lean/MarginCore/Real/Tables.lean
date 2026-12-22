/-
# The code accepts one table for each term

A declaration that a run adds, or opens from the environment, has only valid tables
(`run_tables`); and a term has one valid table (`table_unique`). So the code never sees two
declarations that differ only in how their terms are written. (A declaration opened from a
dependency was checked by the dependency's run.)

P1–P8 do not need this. It makes a statement and its hash one thing: `table e` is the only
table of `(table e).expand`, the term it stands for.
-/
module

public import MarginCore.Real.Host
public import MarginCore.Proofs.Checks
public import MarginCore.Proofs.Table

@[expose] public section

namespace MarginCore

open Aeneas Aeneas.Std Result
open margin_core

/-- **A term has one valid table.** -/
theorem table_unique {e e' : ce.Expr} (h : (table e).Valid) (h' : (table e').Valid)
    (same : (table e).expand = (table e').expand) : e = e' :=
  table_inj (MarginModel.Formats.Draft.valid_unique h h' same)

variable {S : Type} {O : real.Outside S}

/-- **The tables of a run are valid**: those of the module's declarations, and of the
declarations opened from the environment. -/
theorem run_tables {h : real.Real S} {j : Jr} {inp : data.Input ce.Name ce.Decl D32 KId Mod}
    (hc : guest.check (realHost O) h j inp = ok (.Ok ())) :
    (∀ w ∈ inp.own.val, ∀ e ∈ CE.terms w.full, (table e).Valid) ∧
    ∀ x ∈ inp.items.val.take inp.env_proofs.val.length, ∀ e ∈ CE.terms x.decl, (table e).Valid := by
  have hp := check_ok hc
  constructor
  · intro w hw
    have h := hp.user_kinds
    call at h
    have h := all_ok.1 h w (by simpa using hw)
    exact decl_ok_ok (and_ok.1 h).2
  · intro x hx
    obtain ⟨k, hki, hxk⟩ := List.mem_take_iff_getElem.1 hx
    have hk : k < inp.env_proofs.val.length := by omega
    have h := hp.env_opened
    unfold guest.env_opened at h
    steps at h
    obtain ⟨n, hn, h⟩ := h
    have h := all_below_ok.1 h (idx k (lt_max (List.getElem?_eq_getElem hk)).2)
      (by rw [env_len_ok hn]; simpa using hk)
    dsimp only [guest.env_opened.closure.Insts.CoreOpsFunctionFnTupleUsizeBool.call,
      guest.env_opened.closure.Insts.CoreOpsFunctionFnTupleUsizeBool] at h
    steps at h
    obtain ⟨y, hy, p, -, h⟩ := h
    rw [idx_val, List.getElem?_eq_getElem (hki.trans_le (Nat.min_le_right _ _)), hxk,
      Option.some.injEq] at hy
    subst hy
    split at h
    · steps at h
      obtain ⟨leaf, -, hs, -⟩ := h
      exact decl_ok_ok (and_ok.1 hs).2
    · steps at h
      obtain ⟨-, leaf, -, hs, -⟩ := h
      exact decl_ok_ok (and_ok.1 hs).2

end MarginCore
