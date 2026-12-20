import SnowGeneral.Operator

/-! Dissipation of the mean half-turn difference under the lazy coordinate walk. -/
open Snow
open scoped BigOperators

namespace SnowGeneral

private theorem clarkson_mid {p : ℝ} (hp : 2 < p) (a b : ℝ) :
    |b - a| ^ p + (2 : ℝ) ^ p * |(a + b) / 2| ^ p ≤
      (2 : ℝ) ^ p * ((|a| ^ p + |b| ^ p) / 2) := by
  have sqp (t : ℝ) : (t ^ 2) ^ (p / 2) = |t| ^ p := by
    rw [← sq_abs t, ← Real.rpow_two, ← Real.rpow_mul (abs_nonneg t),
      show (2 : ℝ) * (p / 2) = p by ring]
  have h₁ := Real.add_rpow_le_rpow_add (sq_nonneg ((b - a) / 2))
    (sq_nonneg ((a + b) / 2)) (show 1 ≤ p / 2 by linarith)
  rw [sqp, sqp, show ((b - a) / 2) ^ 2 + ((a + b) / 2) ^ 2 =
    (a ^ 2 + b ^ 2) / 2 by ring] at h₁
  have h₂ : ((a ^ 2 + b ^ 2) / 2) ^ (p / 2) ≤ (|a| ^ p + |b| ^ p) / 2 := by
    simpa [Fintype.expect_eq_sum_div_card, Fin.sum_univ_two] using
      lyapunov hp (fun i : Fin 2 => if i = 0 then a else b)
  have h := mul_le_mul_of_nonneg_left (h₁.trans h₂) (show 0 ≤ (2 : ℝ) ^ p by positivity)
  have ht : 2 * |(b - a) / 2| = |b - a| := by
    rw [abs_div, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
    ring
  rw [mul_add, ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (abs_nonneg _), ht] at h
  exact h

section
variable {p : ℝ} {n m : ℕ} [NeZero n]

private theorem lazy_step (hp : 2 < p) (f : Tor n m → ℝ) (c : ℝ) (x : Tor n m) :
    gam p f x ≤ (2 : ℝ) ^ p * (S (fun y => |f y - c| ^ p) x - |S f x - c| ^ p) := by
  have hj := jensen (show 1 ≤ p by linarith)
    (fun j : Fin n => (f x + f (turn x j)) / 2 - c)
  rw [Finset.expect_sub_distrib, Fintype.expect_const] at hj
  rw [mul_sub, le_sub_iff_add_le]
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hj (by positivity))) ?_
  unfold gam S
  rw [Finset.mul_expect, ← Finset.expect_add_distrib, Finset.mul_expect]
  apply Finset.expect_le_expect
  intro j _
  have h := clarkson_mid hp (f x - c) (f (turn x j) - c)
  rw [sub_sub_sub_cancel_right, show (f x - c + (f (turn x j) - c)) / 2 =
    (f x + f (turn x j)) / 2 - c by ring] at h
  exact h

private theorem gam_S_le (hp : 2 < p) (f : Tor n m → ℝ) (x : Tor n m) :
    gam p (S f) x ≤ S (gam p f) x := by
  calc
    _ ≤ 𝔼 j : Fin n, S (fun y => |f (turn y j) - f y| ^ p) x := by
      unfold gam
      apply Finset.expect_le_expect
      intro j _
      have h := S_Jensen (show 1 ≤ p by linarith)
        (fun y => f (y + (2*m) • axis m j) - f y) x
      rw [S_sub, S_shift f ((2*m) • axis m j)] at h
      exact h
    _ = S (gam p f) x := by
      unfold S gam
      rw [Finset.expect_comm]
      apply Finset.expect_congr rfl
      intro i _
      rw [← Finset.expect_div, Finset.expect_add_distrib]

private theorem lazy_energy (hp : 2 < p) (f : Tor n m → ℝ) (c : ℝ) (k : ℕ) :
    ∀ x : Tor n m, ((k : ℝ) + 1) * gam p (S^[k] f) x ≤
      (2 : ℝ) ^ p * (S^[k+1] (fun y => |f y - c| ^ p) x - |S^[k+1] f x - c| ^ p) := by
  induction k with
  | zero =>
    intro x
    simpa only [Nat.cast_zero, zero_add, one_mul, Function.iterate_zero_apply,
      Function.iterate_one] using lazy_step hp f c x
  | succ k ih =>
    intro x
    have h₁ := S_mono ih x
    rw [S_mul, S_mul, S_sub] at h₁
    have hg : gam p (S^[k+1] f) x ≤ S (gam p (S^[k] f)) x := by
      rw [Function.iterate_succ_apply']
      exact gam_S_le hp _ x
    have h₂ := mul_le_mul_of_nonneg_left hg (show 0 ≤ (k : ℝ) + 1 by positivity)
    have h₃ := lazy_step hp (S^[k+1] f) c x
    rw [Nat.cast_succ, Function.iterate_succ_apply' S (k+1) f,
      Function.iterate_succ_apply' S (k+1) (fun y => |f y - c| ^ p)]
    linarith only [h₁, h₂, h₃]

end

/-- Center at the starting point and discard the remaining nonnegative energy. -/
theorem lazy_bound {p : ℝ} (hp : 2 < p) {n m : ℕ} [NeZero n]
    (f : Tor n m → ℝ) (k : ℕ) (x : Tor n m) :
    ((k : ℝ) + 1) * gam p (S^[k] f) x ≤
      (2 : ℝ) ^ p * S^[k+1] (fun y => |f y - f x| ^ p) x := by
  refine (lazy_energy hp f (f x) k x).trans ?_
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)

end SnowGeneral
