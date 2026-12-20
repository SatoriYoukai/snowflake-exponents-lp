import SnowGeneral.Basic

/-! Choosing integral parameters for the contradiction in the general theorem. -/

namespace SnowGeneral

private theorem small_ratio {U t : ℝ} (hU : 0 ≤ U) (ht : 0 < t) :
    ∃ a : ℕ, 0 < a ∧ U / (a : ℝ) ^ t < 1 / 3 := by
  have hu : 0 ≤ 3 * U := by positivity
  obtain ⟨a, ha⟩ := exists_nat_gt ((3 * U) ^ t⁻¹)
  have ha' : 0 < (a : ℝ) := lt_of_le_of_lt (Real.rpow_nonneg hu _) ha
  have h : 3 * U < (a : ℝ) ^ t := (Real.rpow_inv_lt_iff_of_pos hu ha'.le ht).mp ha
  refine ⟨a, by exact_mod_cast ha', ?_⟩
  apply (div_lt_iff₀ (Real.rpow_pos_of_pos ha' t)).mpr
  linarith only [h]

/-- With `n = L * m^2`, the second term depends only on `k,L`, while the
last term decays with exponent `(q - 2) * r` in `m`. -/
theorem parameters {q r A B C D : ℝ} (hq : 2 < q) (hr : 0 < r) (hr1 : r < 1)
    (ha : 0 < A) (hb : 0 < B) (hc : 0 < C) (hd : 0 < D) :
    ∃ k n m : ℕ, 0 < n ∧ 0 < m ∧
      A / ((k : ℝ) + 1) * (D * (2 * ((k : ℝ) + 1)) ^ r) +
      (B * (m : ℝ) ^ 2 / (n : ℝ)) * (D * (2 * (k : ℝ)) ^ r) +
      C * (D * (2 * (n : ℝ) / (m : ℝ) ^ q) ^ r) < 1 := by
  obtain ⟨K, hK, h₁⟩ := small_ratio (U := A * D * (2 : ℝ) ^ r)
    (by positivity) (sub_pos.mpr hr1)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK.ne'
  rw [Nat.cast_succ] at h₁
  have hk : 0 < (k : ℝ) + 1 := by positivity
  have hfirst : A / ((k : ℝ) + 1) * (D * (2 * ((k : ℝ) + 1)) ^ r) < 1 / 3 := by
    calc
      _ = A * D * (2 : ℝ) ^ r / ((k : ℝ) + 1) ^ (1 - r) := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hk.le, Real.rpow_sub hk,
          Real.rpow_one, div_div_eq_mul_div]
        ring
      _ < _ := h₁
  obtain ⟨L, hL, h₂⟩ := small_ratio (U := B * (D * (2 * (k : ℝ)) ^ r))
    (by positivity) (by norm_num : (0 : ℝ) < 1)
  rw [Real.rpow_one] at h₂
  obtain ⟨m, hm, h₃⟩ := small_ratio (U := C * D * (2 * (L : ℝ)) ^ r)
    (by positivity) (mul_pos (sub_pos.mpr hq) hr)
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  let n := L * m ^ 2
  have hn : (n : ℝ) = (L : ℝ) * (m : ℝ) ^ 2 := by
    simp only [n, Nat.cast_mul, Nat.cast_pow]
  refine ⟨k, n, m, Nat.mul_pos hL (pow_pos hm 2), hm, ?_⟩
  have hsecond : (B * (m : ℝ) ^ 2 / (n : ℝ)) * (D * (2 * (k : ℝ)) ^ r) < 1 / 3 := by
    calc
      _ = B * (D * (2 * (k : ℝ)) ^ r) / (L : ℝ) := by
        rw [hn, mul_div_mul_right B _ (pow_ne_zero 2 hm'.ne')]
        ring
      _ < _ := h₂
  have ratio : 2 * (n : ℝ) / (m : ℝ) ^ q = 2 * (L : ℝ) / (m : ℝ) ^ (q - 2) := by
    rw [hn, Real.rpow_sub hm', Real.rpow_two, div_div_eq_mul_div, mul_assoc]
  have hthird : C * (D * (2 * (n : ℝ) / (m : ℝ) ^ q) ^ r) < 1 / 3 := by
    calc
      _ = C * D * (2 * (L : ℝ)) ^ r / (m : ℝ) ^ ((q - 2) * r) := by
        rw [ratio, Real.div_rpow (by positivity : 0 ≤ 2 * (L : ℝ))
          (Real.rpow_nonneg hm'.le (q - 2)) r, ← Real.rpow_mul hm'.le (q - 2) r]
        ring
      _ < _ := h₃
  linarith only [hfirst, hsecond, hthird]

end SnowGeneral
