import Snow.Data
import Snow.Jensen
import Snow.Mazur

/-! Compare a long displacement with the cost of the two averaged faces. -/

open scoped BigOperators

namespace Snow
variable {n m : ℕ} {F : Tor n m → ℕ → ℝ} {s : Finset ℕ} {A : ℝ}

private theorem face_error (hf : Bounds F s A) (x : Tor n m) (j : Fin n) :
    (∑ a ∈ s, (G F j x a - F x a) ^ 4) ≤ A := by
  calc
    _ ≤ ∑ a ∈ s, 𝔼 e : Cube n, (F (x + eraseStep m j e) a - F x a) ^ 4 := by
      refine Finset.sum_le_sum fun a _ => ?_
      simpa only [G, Finset.expect_sub_distrib, Fintype.expect_const] using
        mean_fourth (fun e : Cube n => F (x + eraseStep m j e) a - F x a)
    _ ≤ A := by
      rw [← Finset.expect_sum_comm]
      refine Finset.expect_le Finset.univ_nonempty fun e _ => ?_
      have he : eraseStep m j e = step m (fun i => if i = j then false else e i) := by
        funext i
        by_cases hi : i = j <;> simp [eraseStep, step, hi]
      rw [he]
      exact hf.small x _

private theorem long_scalar (u v p q : ℝ) :
    (u - v) ^ 4 ≤ 64 * ((p - u) ^ 4 + (q - v) ^ 4) + 256 * (phi p - phi q) ^ 2 := by
  linarith only [three_fourth (u - p) (p - q) (q - v), phi_lower p q]

theorem long_cost (hf : Bounds F s A) (x : Tor n m) (j : Fin n) :
    (m : ℝ) ^ 2 ≤ 256 * A + 512 * cost F s j x (2 * m) := by
  let y := x + (2 * m) • axis m j
  have hfar : (m : ℝ) ^ 2 ≤ 2 * ∑ a ∈ s, (F y a - F x a) ^ 4 := hf.far x j
  have hs := Finset.sum_le_sum (s := s) (fun a _ =>
    long_scalar (F y a) (F x a) (G F j y a) (G F j x a))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  change (m : ℝ) ^ 2 ≤ 256 * A + 512 * ∑ a ∈ s, (phi (G F j y a) - phi (G F j x a)) ^ 2
  linarith only [hfar, hs, face_error hf y j, face_error hf x j]

end Snow
