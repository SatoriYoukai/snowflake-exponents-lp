import Snow.Input
import Snow.Data
import Snow.Space

/-! Restrict a putative embedding to the finite torus and center it at the origin. -/
noncomputable section
open scoped BigOperators

namespace Snow

private theorem sq_of_fourth_upper {r t : ℝ} (ht : 0 ≤ t) (h : r ^ 4 ≤ 2 * t ^ 2) :
    r ^ 2 ≤ 2 * t := by
  refine le_of_sq_le_sq ?_ (by positivity)
  calc
    _ = r ^ 4 := by ring
    _ ≤ 2 * t ^ 2 := h
    _ ≤ 4 * t ^ 2 := mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg t)
    _ = _ := by ring

/-- The same finite set of coordinates works for all small steps and all half-turns. -/
theorem realize {L m : ℕ} [NeZero m] {D : ℝ} {f : X → X} (hf : Good D f) :
    ∃ (F : Tor (L ^ 8) m → ℕ → ℝ) (s : Finset ℕ), Bounds F s (2 * D ^ 4 * (L : ℝ) ^ 4) := by
  obtain ⟨P, hdiam, hstep, hfar⟩ := input (n := L ^ 8) (m := m)
  obtain ⟨s, hs⟩ := truncate_X (fun x => f (P x))
  refine ⟨fun x a => f (P x) a - f (P 0) a, s, ?_, ?_, ?_⟩
  · intro x
    have h : ‖P x - P 0‖ ^ 2 ≤ 2 * ((L : ℝ) ^ 4 * (m : ℝ) ^ 2) := by
      refine sq_of_fourth_upper (by positivity) ?_
      have hd := hdiam x 0
      rw [Nat.cast_pow] at hd
      exact hd.trans_eq (by ring)
    refine (hs x 0).2.trans (((hf (P x) (P 0)).2).trans ?_)
    calc
      _ ≤ D ^ 4 * (2 * ((L : ℝ) ^ 4 * (m : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by ring
  · intro x e
    simp only [sub_sub_sub_cancel_right]
    have h : ‖P (x + step m e) - P x‖ ^ 2 ≤ 2 * (L : ℝ) ^ 4 := by
      refine sq_of_fourth_upper (by positivity) ?_
      have hu := hstep x e
      rw [Nat.cast_pow] at hu
      exact hu.trans_eq (by ring)
    refine (hs (x + step m e) x).2.trans (((hf (P (x + step m e)) (P x)).2).trans ?_)
    calc
      _ ≤ D ^ 4 * (2 * (L : ℝ) ^ 4) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by ring
  · intro x j
    simp only [sub_sub_sub_cancel_right]
    refine le_trans ?_ (((hf (P (x + (2 * m) • axis m j)) (P x)).1).trans
      (hs (x + (2 * m) • axis m j) x).1)
    refine le_of_sq_le_sq ?_ (by positivity)
    calc
      _ = (m : ℝ) ^ 4 := by ring
      _ ≤ ‖P (x + (2 * m) • axis m j) - P x‖ ^ 4 := hfar x j
      _ = _ := by ring

end Snow
