import SnowGeneral.Torus
import SnowGeneral.Lazy
import SnowGeneral.Split
import SnowGeneral.Remainder

/-! Combine smoothing by half-turns with the directional cube estimates. -/
noncomputable section
open Snow
open scoped BigOperators
namespace SnowGeneral

def lowC (p : ℝ) : ℝ := 4^p * 2^p
def faceC (p : ℝ) : ℝ := 4^p * torusC p
def stepC (p : ℝ) : ℝ := 4^p * 2 * 2^p

variable {p : ℝ} {n m : ℕ} [NeZero n] [NeZero m]

private theorem low_bound (hp : 2 < p) (f : Tor n m → ℝ) (k : ℕ) :
    half (power p (S^[k] f)) ≤ (2 : ℝ)^p / ((k : ℝ) + 1) * walk (k+1) (power p f) := by
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm]
  change ((k : ℝ) + 1) * (𝔼 x, gam p (S^[k] f) x) ≤ _
  unfold walk power
  rw [Finset.mul_expect, Finset.mul_expect]
  exact Finset.expect_le_expect fun x _ => lazy_bound hp f k x

/-- A scalar inequality expressed entirely in terms of pairwise costs.
The walk with k steps controls the radius, the one with k+1 the low frequencies. -/
theorem scalar (hp : 2 < p) (k : ℕ) (f : Tor n m → ℝ) :
    half (power p f) ≤ est (lowC p / ((k:ℝ)+1)) (faceC p * (m:ℝ)^2 / n)
      (stepC p) k (power p f) := by
  let u := S^[k] f
  let g := fun x => f x - S^[k] f x
  have hr := remainder hp f k
  have ht : 0 ≤ torusC p := (torusC_pos hp).le
  have hg := (torus hp g).trans (mul_le_mul_of_nonneg_left hr.1 (by positivity))
  calc
    _ ≤ _ := split_energy hp f u g (fun x => by dsimp [g,u]; ring)
    _ ≤ (4 : ℝ)^p * ((2 : ℝ)^p / ((k:ℝ)+1) * walk (k+1) (power p f) +
        torusC p * (m:ℝ)^2 / n * walk k (power p f) +
        2 * ((2 : ℝ)^p * micro (power p f))) := by
      exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add (low_bound hp f k) hg)
        (mul_le_mul_of_nonneg_left hr.2 (by norm_num))) (by positivity)
    _ = _ := by unfold est lowC faceC stepC; ring

end SnowGeneral
