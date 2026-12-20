import SnowGeneral.Iterate
import SnowGeneral.Energy

/-! Bounds for the remainder after smoothing by the coordinate walk. -/
open Snow
open scoped BigOperators

namespace SnowGeneral

private theorem pair_bound {p : ℝ} (hp : 1 ≤ p) (a b : ℝ) :
    |a - b| ^ p ≤ (2 : ℝ) ^ p * ((|a| ^ p + |b| ^ p) / 2) := by
  have h : |(a - b) / 2| ^ p ≤ (|a| ^ p + |b| ^ p) / 2 := by
    simpa [sub_eq_add_neg, Fintype.expect_eq_sum_div_card, Fin.sum_univ_two] using
      jensen hp (fun i : Fin 2 => if i = 0 then a else -b)
  have ht : 2 * |(a - b) / 2| = |a - b| := by
    rw [abs_div, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
    ring
  have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ (2 : ℝ) ^ p by positivity)
  rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (abs_nonneg _), ht] at h'
  exact h'

private theorem remainder_mean {p : ℝ} (hp : 1 ≤ p) {n m : ℕ} [NeZero n] [NeZero m]
    (g : Tor n m → ℝ) (k : ℕ) :
    (𝔼 x, |g x - S^[k] g x| ^ p) ≤ (2 : ℝ) ^ p * (𝔼 x, |g x| ^ p) := by
  calc
    _ ≤ 𝔼 x, (2 : ℝ) ^ p * ((|g x| ^ p + S^[k] (fun y => |g y| ^ p) x) / 2) := by
      apply Finset.expect_le_expect
      intro x _
      exact (pair_bound hp _ _).trans (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (add_le_add le_rfl (I_Jensen k hp g x))
          (by norm_num)) (by positivity))
    _ = _ := by
      rw [← Finset.mul_expect, ← Finset.expect_div, Finset.expect_add_distrib, I_mean]
      ring

private theorem micro_swap {n m : ℕ} [NeZero m] (d : Mat n m) :
    micro d = 𝔼 j : Fin n, 𝔼 e : Cube n, 𝔼 x, d (x + eraseStep m j e) x := by
  unfold micro
  rw [Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro j _
  rw [Finset.expect_comm]

theorem remainder {p : ℝ} (hp : 2 < p) {n m : ℕ} [NeZero n] [NeZero m]
    (f : Tor n m → ℝ) (k : ℕ) :
    (𝔼 x, |f x - S^[k] f x| ^ p) ≤ walk k (power p f) ∧
    micro (power p (fun x => f x - S^[k] f x)) ≤ (2 : ℝ) ^ p * micro (power p f) := by
  have hp' : 1 ≤ p := by linarith
  constructor
  · unfold walk power
    apply Finset.expect_le_expect
    intro x _
    have h := I_Jensen k hp' (fun y => f y - f x) x
    rw [I_sub k f (fun _ => f x), I_const] at h
    rw [abs_sub_comm (f x)]
    exact h
  · rw [micro_swap, micro_swap, Finset.mul_expect]
    apply Finset.expect_le_expect
    intro j _
    rw [Finset.mul_expect]
    apply Finset.expect_le_expect
    intro e _
    let z := eraseStep m j e
    have h := remainder_mean hp' (fun x => f (x + z) - f x) k
    rw [I_sub k (fun x => f (x + z)) f, I_shift] at h
    refine le_trans ?_ h
    apply Finset.expect_le_expect
    intro x _
    change |(f (x + z) - S^[k] f (x + z)) - (f x - S^[k] f x)| ^ p ≤
      |(f (x + z) - f x) - (S^[k] f (x + z) - S^[k] f x)| ^ p
    rw [show (f (x + z) - S^[k] f (x + z)) - (f x - S^[k] f x) =
      (f (x + z) - f x) - (S^[k] f (x + z) - S^[k] f x) by ring]

end SnowGeneral
