import Snow.Combine
import Snow.Statement

/-! The half-snowflake of real ℓ⁴ admits no bi-Lipschitz embedding into itself. -/

namespace Snow

/-- The concrete space X is the space of real sequences with summable fourth powers. -/
theorem answer :
    CompleteSpace X ∧ ¬ FiniteDimensional ℝ X ∧
    0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1 ∧
    ∀ D : ℝ, 1 ≤ D → ∀ f : X → X, ∃ x y : X, x ≠ y ∧
      (‖f x - f y‖ < ‖x - y‖ ^ (1 / 2 : ℝ) ∨
       ‖f x - f y‖ > D * ‖x - y‖ ^ (1 / 2 : ℝ)) :=
  answer_of_bad no_good

/-- Naor's Question 36 in normalized form, with no regularity assumptions on the map. -/
theorem exists_snowflake :
    ∃ (Y : Type) (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y) (_ : CompleteSpace Y),
      ¬ FiniteDimensional ℝ Y ∧ ∃ ω : ℝ, 0 < ω ∧ ω < 1 ∧
      ∀ D : ℝ, 1 ≤ D → ∀ f : Y → Y, ∃ x y : Y, x ≠ y ∧
        (‖f x - f y‖ < ‖x - y‖ ^ ω ∨ ‖f x - f y‖ > D * ‖x - y‖ ^ ω) :=
  ⟨X, inferInstance, inferInstance, answer.1, answer.2.1, 1 / 2, answer.2.2⟩

end Snow
