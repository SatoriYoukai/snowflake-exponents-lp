import Snow.Basic

open scoped BigOperators

namespace Snow

variable {I : Type} [Fintype I] [Nonempty I]

theorem mean_sq (g : I → ℝ) : (𝔼 i, g i) ^ 2 ≤ 𝔼 i, (g i) ^ 2 := by
  simpa only [one_mul, one_pow, Fintype.expect_const] using
    Finset.expect_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ)) g

theorem mean_fourth (g : I → ℝ) : (𝔼 i, g i) ^ 4 ≤ 𝔼 i, (g i) ^ 4 := by
  have h := pow_le_pow_left₀ (sq_nonneg _) (mean_sq g) 2
  simpa only [← pow_mul, show (2 : ℕ) * 2 = 4 by rfl] using
    h.trans (mean_sq (fun i => g i ^ 2))

end Snow
