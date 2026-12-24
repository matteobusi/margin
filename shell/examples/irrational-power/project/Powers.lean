import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-- The classical argument: if `√2 ^ √2` is irrational, raise it to `√2` once more. -/
private lemma tower : ((√2 : ℝ) ^ (√2 : ℝ)) ^ (√2 : ℝ) = 2 := by
  rw [← Real.rpow_mul (Real.sqrt_nonneg 2), Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- An irrational number to an irrational power can be rational. -/
theorem irrational_rpow_rational :
    ∃ a b : ℝ, Irrational a ∧ Irrational b ∧ ¬ Irrational (a ^ b) := by
  by_cases h : Irrational ((√2 : ℝ) ^ (√2 : ℝ))
  · refine ⟨_, √2, h, irrational_sqrt_two, ?_⟩
    rw [tower]
    exact fun h => h ⟨2, by norm_num⟩
  · exact ⟨√2, √2, irrational_sqrt_two, irrational_sqrt_two, h⟩
