import Snow.Data
import Snow.Path

open scoped BigOperators

namespace Snow

/-- Sum the path inequality over all axes and retained coordinates. -/
theorem travel {n m : ℕ} [NeZero m] (F : Tor n m → ℕ → ℝ) (s : Finset ℕ) (k : ℕ) :
    (∑ x, ∑ j, cost F s j x k) ≤ (k : ℝ) ^ 2 * ∑ x, ∑ j, cost F s j x 1 := by
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  unfold cost
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  simpa only [one_smul] using path_le (axis m j) k (fun x => phi (G F j x a))

end Snow
