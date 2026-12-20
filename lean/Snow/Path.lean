import Snow.Basic

open scoped BigOperators

namespace Snow

/-- The squared increments of a translate by `k • u` are controlled by those of `u`. -/
theorem path_le {T : Type*} [AddCommGroup T] [Fintype T] (u : T) (k : ℕ) (g : T → ℝ) :
    (∑ x, (g (x + k • u) - g x) ^ 2) ≤ (k : ℝ) ^ 2 * ∑ x, (g (x + u) - g x) ^ 2 := by
  let d : T → ℝ := fun x => g (x + u) - g x
  have telescoping (x : T) :
      (∑ i ∈ Finset.range k, d (x + i • u)) = g (x + k • u) - g x := by
    simpa only [d, add_nsmul, one_smul, ← add_assoc, zero_smul, add_zero] using
      Finset.sum_range_sub (fun i : ℕ => g (x + i • u)) k
  have shift (i : ℕ) : (∑ x, d (x + i • u) ^ 2) = ∑ x, d x ^ 2 :=
    Equiv.sum_comp (Equiv.addRight (i • u)) (fun x => d x ^ 2)
  calc
    _ ≤ ∑ x, (k : ℝ) * ∑ i ∈ Finset.range k, d (x + i • u) ^ 2 := by
      refine Finset.sum_le_sum fun x _ => ?_
      rw [← telescoping x]
      simpa only [Finset.card_range] using
        (sq_sum_le_card_mul_sum_sq (s := Finset.range k) (f := fun i => d (x + i • u)))
    _ = (k : ℝ) ^ 2 * ∑ x, d x ^ 2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp_rw [shift]
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc, ← sq]

end Snow
