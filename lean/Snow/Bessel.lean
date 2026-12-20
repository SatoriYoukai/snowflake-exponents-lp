import Snow.Jensen

/-! First-order Walsh coefficients on the Boolean cube. -/
noncomputable section
open scoped BigOperators

namespace Snow

variable {n : ℕ}

private def reflectBit (j : Fin n) (e : Cube n) : Cube n :=
  fun i => if i = j then !(e i) else e i

private lemma rad_cancel (j : Fin n) (f : Cube n → ℝ)
    (hf : ∀ e, f (reflectBit j e) = f e) :
    (𝔼 e : Cube n, rad (e j) * f e) = 0 := by
  have hi : Function.Involutive (reflectBit j) := by
    intro e
    funext i
    by_cases h : i = j <;> simp [reflectBit, h]
  have h : (𝔼 e : Cube n, rad (e j) * f e) =
      𝔼 e : Cube n, -(rad (e j) * f e) := by
    refine Fintype.expect_bijective (reflectBit j) hi.bijective _ _ ?_
    intro e
    rw [hf e]
    cases he : e j <;> simp [reflectBit, rad, he]
  rw [Finset.expect_neg_distrib] at h
  linarith only [h]

private lemma rad_dot (a : Fin n → ℝ) (j : Fin n) :
    (𝔼 e : Cube n, rad (e j) * (∑ i, a i * rad (e i))) = a j := by
  simp only [Finset.mul_sum, Finset.expect_sum_comm]
  rw [Finset.sum_eq_single j]
  · have h (e : Cube n) : rad (e j) * (a j * rad (e j)) = a j := by
      cases he : e j <;> simp [rad]
    simp only [h, Fintype.expect_const]
  · intro i _ hij
    apply rad_cancel j (fun e => a i * rad (e i))
    intro e
    simp [reflectBit, hij]
  · simp

private lemma rad_pairing (a : Fin n → ℝ) (f : Cube n → ℝ) :
    (𝔼 e : Cube n, (∑ j, a j * rad (e j)) * f e) =
      ∑ j, a j * (𝔼 e : Cube n, rad (e j) * f e) := by
  simp only [Finset.sum_mul, Finset.expect_sum_comm, mul_assoc, Finset.mul_expect]

/-- Bessel's inequality followed by the fourth-moment bound. The constant
subtracted on the right can be chosen independently of the cube average. -/
theorem bessel4 (g : Cube n → ℝ) (v : ℝ) :
    (∑ j : Fin n, (𝔼 e : Cube n, rad (e j) * g e) ^ 2) ^ 2 ≤
      𝔼 e : Cube n, (g e - v) ^ 4 := by
  let a (j : Fin n) := 𝔼 e : Cube n, rad (e j) * g e
  let p (e : Cube n) := ∑ j, a j * rad (e j)
  let S := ∑ j, a j ^ 2
  have hcenter (j : Fin n) : (𝔼 e : Cube n, rad (e j) * (g e - v)) = a j := by
    simp only [mul_sub, Finset.expect_sub_distrib,
      rad_cancel j (fun _ => v) (fun _ => rfl), sub_zero, a]
  have hproj (j : Fin n) : (𝔼 e : Cube n, rad (e j) * p e) = a j := rad_dot a j
  have hpg : (𝔼 e : Cube n, p e * (g e - v)) = S := by
    calc
      _ = ∑ j, a j * (𝔼 e : Cube n, rad (e j) * (g e - v)) :=
        rad_pairing a (fun e => g e - v)
      _ = S := by simp only [hcenter, S, sq]
  have hpp : (𝔼 e : Cube n, p e * p e) = S := by
    calc
      _ = ∑ j, a j * (𝔼 e : Cube n, rad (e j) * p e) := rad_pairing a p
      _ = S := by simp only [hproj, S, sq]
  have hbound : S ≤ 𝔼 e : Cube n, (g e - v) ^ 2 := by
    have h : 0 ≤ 𝔼 e : Cube n,
        ((g e - v) ^ 2 - 2 * (p e * (g e - v)) + p e * p e) := by
      apply Finset.expect_nonneg
      intro e _
      nlinarith only [sq_nonneg ((g e - v) - p e)]
    rw [Finset.expect_add_distrib, Finset.expect_sub_distrib, ← Finset.mul_expect,
      hpg, hpp] at h
    linarith only [h]
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc
    S ^ 2 ≤ (𝔼 e : Cube n, (g e - v) ^ 2) ^ 2 := pow_le_pow_left₀ hS hbound _
    _ ≤ 𝔼 e : Cube n, (g e - v) ^ 4 := by
      refine (mean_sq (fun e : Cube n => (g e - v) ^ 2)).trans_eq ?_
      apply Finset.expect_congr rfl
      intro e _
      ring

end Snow
