import SnowGeneral.Jensen
import Snow.Bessel

/-! The second-moment estimate for first-order Walsh coefficients. -/
noncomputable section
open scoped BigOperators
open Snow

namespace SnowGeneral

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

/-- Orthogonality of the signs controls the sum before raising to the power p/2. -/
theorem bessel (g : Cube n → ℝ) :
    (∑ j : Fin n, (𝔼 e : Cube n, rad (e j) * g e) ^ 2) ≤ 𝔼 e : Cube n, (g e) ^ 2 := by
  let a (j : Fin n) := 𝔼 e : Cube n, rad (e j) * g e
  let p (e : Cube n) := ∑ j, a j * rad (e j)
  let T := ∑ j, a j ^ 2
  have hproj (j : Fin n) : (𝔼 e : Cube n, rad (e j) * p e) = a j := rad_dot a j
  have hpg : (𝔼 e : Cube n, p e * g e) = T := by
    calc
      _ = ∑ j, a j * (𝔼 e : Cube n, rad (e j) * g e) := rad_pairing a g
      _ = T := by simp only [T, a, sq]
  have hpp : (𝔼 e : Cube n, p e * p e) = T := by
    calc
      _ = ∑ j, a j * (𝔼 e : Cube n, rad (e j) * p e) := rad_pairing a p
      _ = T := by simp only [hproj, T, sq]
  have h : 0 ≤ 𝔼 e : Cube n, ((g e) ^ 2 - 2 * (p e * g e) + p e * p e) := by
    apply Finset.expect_nonneg
    intro e _
    nlinarith only [sq_nonneg (g e - p e)]
  rw [Finset.expect_add_distrib, Finset.expect_sub_distrib, ← Finset.mul_expect,
    hpg, hpp] at h
  change T ≤ 𝔼 e : Cube n, (g e) ^ 2
  linarith only [h]

end SnowGeneral
