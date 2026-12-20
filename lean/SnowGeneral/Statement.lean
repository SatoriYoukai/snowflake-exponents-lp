import SnowGeneral.Basic

/-! Recover the normalized snowflake inequalities from the obstruction in p-th powers. -/
open MeasureTheory
open scoped ENNReal

namespace SnowGeneral

theorem general_of_bad {q p α : ℝ} (hq : 2 < q) (hqp : q ≤ p) (ha : 0 < α)
    (ha' : α < q / p) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal p)]
    (bad : ∀ (D : ℝ), 0 < D → ∀ f : Source q → Target p μ, ¬ (∀ x y,
      (‖x - y‖ ^ q) ^ (α * p / q) ≤ ‖f x - f y‖ ^ p ∧
      ‖f x - f y‖ ^ p ≤ D * (‖x - y‖ ^ q) ^ (α * p / q))) :
    ∀ D : ℝ, 1 ≤ D → ∀ f : Source q → Target p μ, ∃ x y : Source q, x ≠ y ∧
      (‖f x - f y‖ < ‖x - y‖ ^ α ∨ ‖f x - f y‖ > D * ‖x - y‖ ^ α) := by
  have hq0 : 0 < q := lt_trans (by norm_num) hq
  have hp : 0 < p := hq0.trans_le hqp
  have hα : α ∈ Set.Ioo (0 : ℝ) 1 := ⟨ha, ha'.trans_le ((div_le_one hp).mpr hqp)⟩
  intro D hD f
  have hD0 : 0 < D := zero_lt_one.trans_le hD
  by_contra hn
  apply bad (D ^ p) (Real.rpow_pos_of_pos hD0 p) f
  intro x y
  have hpow : (‖x - y‖ ^ q) ^ (α * p / q) = (‖x - y‖ ^ α) ^ p := by
    rw [← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _),
      mul_div_cancel₀ _ hq0.ne']
  rw [hpow]
  by_cases hxy : x = y
  · subst y
    simp [Real.zero_rpow hα.1.ne', Real.zero_rpow hp.ne']
  have hlo : ‖x - y‖ ^ α ≤ ‖f x - f y‖ :=
    le_of_not_gt fun e => hn ⟨x, y, hxy, Or.inl e⟩
  have hhi : ‖f x - f y‖ ≤ D * ‖x - y‖ ^ α :=
    le_of_not_gt fun e => hn ⟨x, y, hxy, Or.inr e⟩
  have hnonneg := Real.rpow_nonneg (norm_nonneg (x - y)) α
  refine ⟨Real.rpow_le_rpow hnonneg hlo hp.le, ?_⟩
  rw [← Real.mul_rpow hD0.le hnonneg]
  exact Real.rpow_le_rpow (norm_nonneg _) hhi hp.le

end SnowGeneral
