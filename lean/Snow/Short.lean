import Snow.Data
import Snow.Jensen
import Snow.Bessel
import Snow.Shift
import Snow.Mazur

/-! Simultaneous control of the unit increments after averaging off each axis. -/
open scoped BigOperators

namespace Snow

theorem short_cost {n m : ℕ} [NeZero m] {F : Tor n m → ℕ → ℝ} {s : Finset ℕ} {A : ℝ}
    (hf : Bounds F s A) (x : Tor n m) :
    (m : ℝ) * (∑ j, cost F s j x 1) ≤ 128 * (m : ℝ) ^ 2 * A := by
  have hm : 1 ≤ (m : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
  have hH : (∑ a ∈ s, (H F x a) ^ 4) ≤ (m : ℝ) ^ 2 * A := by
    calc
      _ ≤ ∑ a ∈ s, 𝔼 e : Cube n, (F (x + step m e) a) ^ 4 :=
        Finset.sum_le_sum fun a _ => mean_fourth (fun e : Cube n => F (x + step m e) a)
      _ ≤ _ := by
        rw [← Finset.expect_sum_comm]
        exact Finset.expect_le Finset.univ_nonempty fun e _ => hf.size (x + step m e)
  have hB : (∑ a ∈ s, (∑ j, (B F x a j) ^ 2) ^ 2) ≤ A := by
    calc
      _ ≤ ∑ a ∈ s, 𝔼 e : Cube n, (F (x + step m e) a - F x a) ^ 4 :=
        Finset.sum_le_sum fun a _ => bessel4 (fun e : Cube n => F (x + step m e) a) (F x a)
      _ ≤ _ := by
        rw [← Finset.expect_sum_comm]
        exact Finset.expect_le Finset.univ_nonempty fun e _ => hf.small x e
  have hstep (j : Fin n) : cost F s j x 1 =
      ∑ a ∈ s, (phi (H F x a + B F x a j) - phi (H F x a - B F x a j)) ^ 2 := by
    unfold cost
    refine Finset.sum_congr rfl ?_
    intro a _
    rw [one_smul, G_add_eq, G_eq]
  calc
    _ ≤ ∑ a ∈ s, 64 * ((H F x a) ^ 4 + (m : ℝ) ^ 2 * (∑ j, (B F x a j) ^ 2) ^ 2) := by
      simp only [hstep]
      rw [Finset.sum_comm, Finset.mul_sum]
      exact Finset.sum_le_sum fun a _ => phi_upper hm (H F x a) (B F x a)
    _ ≤ _ := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
      linarith only [hH, mul_le_mul_of_nonneg_left hB (sq_nonneg (m : ℝ))]

end Snow
