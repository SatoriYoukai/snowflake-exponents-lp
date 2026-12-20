import Snow.Basic

/-! Scalar estimates for the signed square map. -/

open scoped BigOperators

namespace Snow

theorem phi_lower (s t : ℝ) : (s - t) ^ 4 ≤ 4 * (phi s - phi t) ^ 2 := by
  have opposite : (s - t) ^ 4 ≤ 4 * (s ^ 2 + t ^ 2) ^ 2 := by
    have h : (s - t) ^ 2 ≤ 2 * (s ^ 2 + t ^ 2) := by
      linarith only [sq_nonneg (s + t)]
    linarith only [pow_le_pow_left₀ (sq_nonneg (s - t)) h 2]
  have same (h : 0 ≤ s * t) : (s - t) ^ 4 ≤ 4 * (s ^ 2 - t ^ 2) ^ 2 := by
    linarith only [mul_nonneg h (sq_nonneg (s - t)), sq_nonneg (s ^ 2 - t ^ 2)]
  unfold phi
  rcases le_total 0 s with hs | hs <;> rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg hs, abs_of_nonneg ht]
    linarith only [same (mul_nonneg hs ht)]
  · rw [abs_of_nonneg hs, abs_of_nonpos ht]
    linarith only [opposite]
  · rw [abs_of_nonpos hs, abs_of_nonneg ht]
    linarith only [opposite]
  · rw [abs_of_nonpos hs, abs_of_nonpos ht]
    linarith only [same (mul_nonneg_of_nonpos_of_nonpos hs ht)]

private theorem three_sq_bound (p q r : ℝ) :
    (p + q + r) ^ 2 ≤ 3 * (p ^ 2 + q ^ 2 + r ^ 2) := by
  linarith only [sq_nonneg (p - q), sq_nonneg (q - r), sq_nonneg (r - p)]

theorem three_fourth (p q r : ℝ) :
    (p + q + r) ^ 4 ≤ 64 * (p ^ 4 + q ^ 4 + r ^ 4) := by
  have h := pow_le_pow_left₀ (sq_nonneg (p + q + r)) (three_sq_bound p q r) 2
  linarith only [h, three_sq_bound (p ^ 2) (q ^ 2) (r ^ 2),
    sq_nonneg (p ^ 2), sq_nonneg (q ^ 2), sq_nonneg (r ^ 2)]

private theorem phi_difference (s t : ℝ) :
    (phi s - phi t) ^ 2 ≤ 2 * (s ^ 2 + t ^ 2) * (s - t) ^ 2 := by
  have h : (|s| - |t|) ^ 2 ≤ (s - t) ^ 2 :=
    sq_le_sq.mpr (abs_abs_sub_abs_le_abs_sub s t)
  calc
    (phi s - phi t) ^ 2 = ((s - t) * |s| + t * (|s| - |t|)) ^ 2 := by
      unfold phi
      ring
    _ ≤ 2 * (((s - t) * |s|) ^ 2 + (t * (|s| - |t|)) ^ 2) := by
      linarith only [sq_nonneg ((s - t) * |s| - t * (|s| - |t|))]
    _ ≤ 2 * (s ^ 2 + t ^ 2) * (s - t) ^ 2 := by
      rw [mul_pow, mul_pow, sq_abs]
      linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg t)]

private theorem weighted_bound (m h T : ℝ) (hm : 1 ≤ m) :
    m * (16 * (h ^ 2 + T) * T) ≤ 64 * (h ^ 4 + m ^ 2 * T ^ 2) := by
  have hm₀ : 0 ≤ m := zero_le_one.trans hm
  linarith only [sq_nonneg (h ^ 2 - m * T), sq_nonneg (h ^ 2), sq_nonneg (m * T),
    mul_nonneg (sub_nonneg.mpr hm) (mul_nonneg hm₀ (sq_nonneg T))]

theorem phi_upper {n : ℕ} {m : ℝ} (hm : 1 ≤ m) (h : ℝ) (b : Fin n → ℝ) :
    m * (∑ j, (phi (h + b j) - phi (h - b j)) ^ 2) ≤
      64 * (h ^ 4 + m ^ 2 * (∑ j, (b j) ^ 2) ^ 2) := by
  let T := ∑ j, (b j) ^ 2
  refine le_trans ?_ (weighted_bound m h T hm)
  refine mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hm)
  calc
    (∑ j, (phi (h + b j) - phi (h - b j)) ^ 2) ≤
        ∑ j, 16 * (h ^ 2 + T) * (b j) ^ 2 := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hjT : (b j) ^ 2 ≤ T :=
        Finset.single_le_sum (f := fun i => (b i) ^ 2) (fun i _ => sq_nonneg (b i)) hj
      linarith only [phi_difference (h + b j) (h - b j),
        mul_le_mul_of_nonneg_right hjT (sq_nonneg (b j))]
    _ = 16 * (h ^ 2 + T) * T := by rw [← Finset.mul_sum]

end Snow
