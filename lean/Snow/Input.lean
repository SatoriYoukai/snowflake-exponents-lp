import Snow.Data
import Snow.Space
import Snow.Cycle

/-! A product of square boundaries in real ℓ⁴. -/
noncomputable section
open scoped BigOperators

namespace Snow
variable {n m : ℕ}

private def chart (x : Tor n m) (i : Fin n × Bool) : ℝ :=
  square (x i.1) i.2

private theorem chart_upper (x y : Tor n m) (r : ℝ)
    (h : ∀ i, |chart x i - chart y i| ≤ r) :
    (∑ i, (chart x i - chart y i) ^ 4) ≤ 2 * (n : ℝ) * r ^ 4 := by
  have h4 : Even (4 : ℕ) := ⟨2, rfl⟩
  calc
    _ ≤ ∑ _i : Fin n × Bool, r ^ 4 := by
      refine Finset.sum_le_sum fun i _ => ?_
      simpa only [h4.pow_abs] using pow_le_pow_left₀ (abs_nonneg _) (h i) 4
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_bool, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
      ring

/-- Each cyclic factor uses two coordinates. A simultaneous unit step moves
each coordinate by at most one, and a half-turn separates a single pair. -/
theorem input [NeZero m] :
    ∃ P : Tor n m → X,
      (∀ x y, ‖P x - P y‖ ^ 4 ≤ 2 * (n : ℝ) * (m : ℝ) ^ 4) ∧
      (∀ x e, ‖P (x + step m e) - P x‖ ^ 4 ≤ 2 * (n : ℝ)) ∧
      (∀ x j, (m : ℝ) ^ 4 ≤ ‖P (x + (2 * m) • axis m j) - P x‖ ^ 4) := by
  obtain ⟨ι, hι⟩ := fill_X (Fin n × Bool)
  refine ⟨fun x => ι (chart x), ?_, ?_, ?_⟩
  · intro x y
    rw [hι]
    apply chart_upper
    rintro ⟨j, b⟩
    have hx := square_range (x j) b
    have hy := square_range (y j) b
    change |square (x j) b - square (y j) b| ≤ (m : ℝ)
    exact abs_le.mpr ⟨by linarith only [hx.1, hy.2], by linarith only [hx.2, hy.1]⟩
  · intro x e
    rw [hι]
    have h : ∀ i, |chart (x + step m e) i - chart x i| ≤ 1 := by
      rintro ⟨j, b⟩
      cases he : e j with
      | false => simp [chart, step, he]
      | true => simpa [chart, step, he] using square_step (x j) b
    simpa only [one_pow, mul_one] using chart_upper (x + step m e) x 1 h
  · intro x j
    rw [hι]
    obtain ⟨b, hb⟩ := square_far (x j)
    have h4 : Even (4 : ℕ) := ⟨2, rfl⟩
    have hz : (x + (2 * m) • axis m j) j = x j + ((2 * m : ℕ) : ZMod (4 * m)) := by
      rw [Pi.add_apply, Pi.smul_apply]
      simp [axis, nsmul_eq_mul]
    calc
      _ ≤ (chart (x + (2 * m) • axis m j) (j, b) - chart x (j, b)) ^ 4 := by
        simp only [chart, hz]
        simpa only [h4.pow_abs] using pow_le_pow_left₀ (Nat.cast_nonneg _) hb 4
      _ ≤ _ := Finset.single_le_sum
        (f := fun i => (chart (x + (2 * m) • axis m j) i - chart x i) ^ 4)
        (fun _ _ => by positivity) (Finset.mem_univ (j, b))

end Snow
