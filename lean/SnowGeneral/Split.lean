import SnowGeneral.Energy
import SnowGeneral.Jensen

/-! Splitting a half-turn into a smoothed increment, a face increment,
and one approximation error at each end. -/
open Snow
open scoped BigOperators

namespace SnowGeneral

private theorem four_terms {p : ℝ} (hp : 1 ≤ p) (a b c d : ℝ) :
    |a + b + c + d| ^ p ≤ (4 : ℝ) ^ p * (|a| ^ p + |b| ^ p + |c| ^ p + |d| ^ p) := by
  have hj : |(a + b + c + d) / 4| ^ p ≤ (|a| ^ p + |b| ^ p + |c| ^ p + |d| ^ p) / 4 := by
    simpa [Fintype.expect_eq_sum_div_card, Fin.sum_univ_four, add_assoc] using
      jensen hp ![a, b, c, d]
  have hd : |a + b + c + d| = 4 * |(a + b + c + d) / 4| := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    ring
  rw [hd, Real.mul_rpow (by norm_num) (abs_nonneg _)]
  exact mul_le_mul_of_nonneg_left (hj.trans (div_le_self (by positivity) (by norm_num)))
    (by positivity)

private theorem face_error {p : ℝ} (hp : 1 ≤ p) {n m : ℕ} (g : Tor n m → ℝ)
    (j : Fin n) (x : Tor n m) :
    |face g j x - g x| ^ p ≤ 𝔼 e : Cube n, power p g (x + eraseStep m j e) x := by
  have h := jensen hp (fun e : Cube n => g (x + eraseStep m j e) - g x)
  rw [Finset.expect_sub_distrib, Fintype.expect_const] at h
  exact h

theorem split_energy {p : ℝ} (hp : 2 < p) {n m : ℕ} [NeZero n] [NeZero m]
    (f u g : Tor n m → ℝ) (he : ∀ x, f x = u x + g x) :
    half (power p f) ≤ (4 : ℝ) ^ p * (half (power p u) +
      (𝔼 x, 𝔼 j, |face g j (turn x j) - face g j x| ^ p) + 2 * micro (power p g)) := by
  have hp' : 1 ≤ p := by linarith
  let R (x : Tor n m) (j : Fin n) := 𝔼 e : Cube n, power p g (x + eraseStep m j e) x
  have hpt (x y : Tor n m) (j : Fin n) :
      power p f y x ≤ (4 : ℝ) ^ p * (power p u y x +
        |face g j y - face g j x| ^ p + R y j + R x j) := by
    have hdiff : f y - f x = u y - u x + (face g j y - face g j x) +
        (g y - face g j y) + (face g j x - g x) := by
      rw [he y, he x]
      ring
    unfold power
    rw [hdiff]
    refine (four_terms hp' _ _ _ _).trans ?_
    rw [abs_sub_comm (g y) (face g j y)]
    exact mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add le_rfl (face_error hp' g j y)) (face_error hp' g j x))
      (by positivity)
  have hshift : (𝔼 x, 𝔼 j, R (turn x j) j) = 𝔼 x, 𝔼 j, R x j := by
    have h (j : Fin n) : (𝔼 x, R (turn x j) j) = 𝔼 x, R x j :=
      Fintype.expect_equiv (Equiv.addRight ((2 * m) • axis m j)) _
        (fun x => R x j) (fun _ => rfl)
    rw [Finset.expect_comm]
    simp only [h]
    exact Finset.expect_comm _ _ _
  calc
    _ ≤ 𝔼 x, 𝔼 j, (4 : ℝ) ^ p * (power p u (turn x j) x +
        |face g j (turn x j) - face g j x| ^ p + R (turn x j) j + R x j) :=
      Finset.expect_le_expect fun x _ => Finset.expect_le_expect fun j _ => hpt x (turn x j) j
    _ = _ := by
      simp only [← Finset.mul_expect, Finset.expect_add_distrib, hshift]
      rw [add_assoc _ (𝔼 x, 𝔼 j, R x j), ← two_mul]
      rfl

end SnowGeneral
