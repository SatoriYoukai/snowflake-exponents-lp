import Snow.Data
import Snow.Space

/-! Pass from the fourth-power obstruction to the normalized snowflake inequalities. -/
namespace Snow

theorem answer_of_bad (h : ∀ (D : ℝ) (f : X → X), ¬ Good D f) :
    CompleteSpace X ∧ ¬ FiniteDimensional ℝ X ∧
    0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1 ∧
    ∀ D : ℝ, 1 ≤ D → ∀ f : X → X, ∃ x y : X, x ≠ y ∧
      (‖f x - f y‖ < ‖x - y‖ ^ (1 / 2 : ℝ) ∨
       ‖f x - f y‖ > D * ‖x - y‖ ^ (1 / 2 : ℝ)) := by
  refine ⟨inferInstance, infinite_X, by norm_num, by norm_num, ?_⟩
  intro D _ f
  by_contra hn
  apply h D f
  intro x y
  by_cases hxy : x = y
  · subst y
    simp
  have hlo : ‖x - y‖ ^ (1 / 2 : ℝ) ≤ ‖f x - f y‖ := by
    exact le_of_not_gt fun e => hn ⟨x, y, hxy, Or.inl e⟩
  have hhi : ‖f x - f y‖ ≤ D * ‖x - y‖ ^ (1 / 2 : ℝ) := by
    exact le_of_not_gt fun e => hn ⟨x, y, hxy, Or.inr e⟩
  have hp : (‖x - y‖ ^ (1 / 2 : ℝ)) ^ (4 : ℕ) = ‖x - y‖ ^ 2 := by
    rw [← Real.sqrt_eq_rpow, show (4 : ℕ) = 2 * 2 by rfl, pow_mul,
      Real.sq_sqrt (norm_nonneg _)]
  constructor
  · simpa only [hp] using
      pow_le_pow_left₀ (Real.rpow_nonneg (norm_nonneg _) _) hlo 4
  · simpa only [mul_pow, hp] using pow_le_pow_left₀ (norm_nonneg _) hhi 4

end Snow
