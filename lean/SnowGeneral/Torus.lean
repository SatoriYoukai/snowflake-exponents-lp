import SnowGeneral.Mazur
import SnowGeneral.Moment
import Snow.Shift
import Snow.Path

/-! A scalar torus inequality with an uncentered moment on the right.
The Boolean cube uses steps of size one, so a half-turn takes `2 * m` steps. -/
noncomputable section
open Snow
open scoped BigOperators

namespace SnowGeneral

def torusC (p : ℝ) : ℝ := 4 * mazurLo p * mazurHi p

theorem torusC_pos {p : ℝ} (hp : 2 < p) : 0 < torusC p := by
  unfold torusC
  exact mul_pos (mul_pos (by norm_num) (mazurLo_pos hp)) (mazurHi_pos hp)

variable {p : ℝ} {n m : ℕ}

private theorem unit_bound (hp : 2 < p) (f : Tor n m → ℝ) (x : Tor n m) :
    (∑ j, (M p (face f j (x + axis m j)) - M p (face f j x)) ^ 2) ≤
      mazurHi p * 𝔼 e : Cube n, |f (x + step m e)| ^ p := by
  let F : Tor n m → ℕ → ℝ := fun y _ => f y
  let g : Cube n → ℝ := fun e => f (x + step m e)
  have hface (j : Fin n) :
      (M p (face f j (x + axis m j)) - M p (face f j x)) ^ 2 =
        (M p (H F x 0 + B F x 0 j) - M p (H F x 0 - B F x 0 j)) ^ 2 := by
    change (M p (G F j (x + axis m j) 0) - M p (G F j x 0)) ^ 2 = _
    rw [G_add_eq, G_eq]
  simp_rw [hface]
  exact (mazur_hi hp (H F x 0) (B F x 0) (𝔼 e, (g e) ^ 2)
      (mean_sq g) (bessel g)).trans
    (mul_le_mul_of_nonneg_left (lyapunov hp g) (mazurHi_pos hp).le)

private theorem mean_path {T : Type} [AddCommGroup T] [Fintype T]
    (u : T) (k : ℕ) (g : T → ℝ) :
    (𝔼 x, (g (x + k • u) - g x) ^ 2) ≤ (k : ℝ) ^ 2 * 𝔼 x, (g (x + u) - g x) ^ 2 := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (path_le u k g) (Nat.cast_nonneg _)

private theorem mean_cube [NeZero m] (v : Tor n m → ℝ) :
    (𝔼 x, 𝔼 e : Cube n, v (x + step m e)) = 𝔼 x, v x := by
  have shift (e : Cube n) : (𝔼 x, v (x + step m e)) = 𝔼 x, v x :=
    Fintype.expect_bijective (Equiv.addRight (step m e))
      (Equiv.addRight (step m e)).bijective (fun x => v (x + step m e)) v (fun _ => rfl)
  rw [Finset.expect_comm]
  simp only [shift, Fintype.expect_const]

private theorem axes_mean (g : Fin n → ℝ) :
    (n : ℝ) * (𝔼 j, g j) = ∑ j, g j := by
  simpa only [Fintype.card_fin] using Fintype.card_mul_expect g

/-- Mean over both the base point and the direction of a half-turn. -/
theorem torus {p : ℝ} (hp : 2 < p) {n m : ℕ} [NeZero n] [NeZero m] (f : Tor n m → ℝ) :
    (𝔼 x, 𝔼 j, |face f j (turn x j) - face f j x| ^ p) ≤
      (torusC p * (m : ℝ) ^ 2 / n) * 𝔼 x, |f x| ^ p := by
  let d (j : Fin n) (x : Tor n m) := (M p (face f j (x + axis m j)) - M p (face f j x)) ^ 2
  have hunit : (𝔼 x, ∑ j, d j x) ≤ mazurHi p * 𝔼 x, |f x| ^ p := by
    calc
      _ ≤ 𝔼 x, mazurHi p * 𝔼 e : Cube n, |f (x + step m e)| ^ p :=
        Finset.expect_le_expect fun x _ => unit_bound hp f x
      _ = _ := by
        rw [← Finset.mul_expect, mean_cube (fun x => |f x| ^ p)]
  have hlong (j : Fin n) : (𝔼 x, |face f j (turn x j) - face f j x| ^ p) ≤
      mazurLo p * (((2 * m : ℕ) : ℝ) ^ 2 * 𝔼 x, d j x) := by
    calc
      _ ≤ 𝔼 x, mazurLo p * (M p (face f j (turn x j)) - M p (face f j x)) ^ 2 :=
        Finset.expect_le_expect fun x _ => mazur_lo hp _ _
      _ ≤ _ := by
        rw [← Finset.mul_expect]
        exact mul_le_mul_of_nonneg_left
          (mean_path (axis m j) (2 * m) (fun x => M p (face f j x))) (mazurLo_pos hp).le
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  rw [div_mul_eq_mul_div, le_div_iff₀ hn, mul_comm _ (n : ℝ), Finset.mul_expect]
  simp only [axes_mean]
  calc
    _ ≤ mazurLo p * (((2 * m : ℕ) : ℝ) ^ 2 * 𝔼 x, ∑ j, d j x) := by
      rw [Finset.expect_sum_comm, Finset.expect_sum_comm, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => hlong j
    _ ≤ mazurLo p * (((2 * m : ℕ) : ℝ) ^ 2 * (mazurHi p * 𝔼 x, |f x| ^ p)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hunit (sq_nonneg _))
        (mazurLo_pos hp).le
    _ = _ := by
      rw [torusC, Nat.cast_mul, Nat.cast_ofNat]
      ring

end SnowGeneral
