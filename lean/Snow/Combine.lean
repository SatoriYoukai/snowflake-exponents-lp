import Snow.Short
import Snow.Long
import Snow.Travel
import Snow.Realize

/-! Combine the two energy bounds, then choose a large enough finite torus. -/

open scoped BigOperators
namespace Snow

theorem obstruction {n m : ℕ} [NeZero m] {F : Tor n m → ℕ → ℝ} {s : Finset ℕ}
    {A : ℝ} (hf : Bounds F s A) :
    (n : ℝ) * (m : ℝ)^2 ≤ 256 * n * A + 262144 * (m : ℝ)^3 * A := by
  let t : ℝ := Fintype.card (Tor n m)
  have ht : 0 < t := by
    dsimp [t]
    exact_mod_cast Fintype.card_pos
  have hl := Finset.sum_le_sum (s := Finset.univ) (fun x _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => long_cost hf x j))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hl
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun x _ => short_cost hf x)
  rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  have hp := travel F s (2*m)
  rw [Nat.cast_mul, Nat.cast_ofNat] at hp
  apply le_of_mul_le_mul_left _ ht
  dsimp [t]
  linarith only [hl, hp, mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg m)]

/-- Explicit distortion bound at the scale n = L⁸ and m = L³. -/
theorem scale_bound {D : ℝ} {f : X → X} (hf : Good D f) (L : ℕ) (hL : 0 < L) :
    (L : ℝ) ≤ 524800 * D^4 := by
  have : NeZero (L^3) := ⟨ne_of_gt (pow_pos hL _)⟩
  obtain ⟨F, s, h⟩ := realize (L := L) (m := L^3) hf
  have ho := obstruction h
  push_cast at ho
  have hp : 0 < (L : ℝ) := by exact_mod_cast hL
  have hone : 1 ≤ (L : ℝ) := by exact_mod_cast hL
  have ht : 0 ≤ D^4 * (L:ℝ)^12 * ((L:ℝ) - 1) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hone)
  apply le_of_mul_le_mul_right _ (pow_pos hp 13)
  linarith only [ho, ht]

theorem no_good (D : ℝ) (f : X → X) : ¬ Good D f := by
  intro hf
  obtain ⟨L,hL⟩ := exists_nat_gt (524800 * D^4)
  have hp : (0:ℝ) < L := lt_of_le_of_lt (by positivity) hL
  exact (not_le.mpr hL) (scale_bound hf L (by exact_mod_cast hp))

end Snow
