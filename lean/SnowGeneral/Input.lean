import SnowGeneral.Source
import Snow.Cycle

/-! Normalized square coordinates and incremental control along half-turns. -/
noncomputable section
open Snow
open scoped ENNReal BigOperators

namespace SnowGeneral

section
variable {n m : ℕ} {q : ℝ}

private def chart (x : Tor n m) (i : Fin n × Bool) : ℝ :=
  square (x i.1) i.2 / (m : ℝ)

private lemma chart_dist (x y : Tor n m) (i : Fin n × Bool) :
    |chart x i - chart y i| = |square (x i.1) i.2 - square (y i.1) i.2| / (m : ℝ) := by
  unfold chart
  rw [← sub_div, abs_div, abs_of_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

variable [NeZero m]

private lemma chart_bound (x y : Tor n m) (i : Fin n × Bool) :
    |chart x i - chart y i| ≤ 1 := by
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  rw [chart_dist, div_le_one hm]
  have hx := square_range (x i.1) i.2
  have hy := square_range (y i.1) i.2
  exact abs_le.mpr ⟨by linarith only [hx.1, hy.2], by linarith only [hx.2, hy.1]⟩

private lemma chart_far (hq : 0 ≤ q) (x : Tor n m) (j : Fin n) :
    1 ≤ ∑ i, |chart (turn x j) i - chart x i| ^ q := by
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  obtain ⟨b, hb⟩ := square_far (x j)
  have hz : turn x j j = x j + ((2 * m : ℕ) : ZMod (4 * m)) := by
    unfold turn
    rw [Pi.add_apply, Pi.smul_apply]
    simp [axis, nsmul_eq_mul]
  have hd : 1 ≤ |chart (turn x j) (j, b) - chart x (j, b)| := by
    rw [chart_dist, one_le_div hm]
    simpa only [hz] using hb
  calc
    _ ≤ |chart (turn x j) (j, b) - chart x (j, b)| ^ q := by
      simpa only [Real.one_rpow] using Real.rpow_le_rpow zero_le_one hd hq
    _ ≤ _ := Finset.single_le_sum
      (f := fun i => |chart (turn x j) i - chart x i| ^ q)
      (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) (Finset.mem_univ (j, b))

private lemma chart_step (hq : 0 ≤ q) (x : Tor n m) (e : Cube n) :
    (∑ i, |chart (x + step m e) i - chart x i| ^ q) ≤ 2 * (n : ℝ) / (m : ℝ) ^ q := by
  calc
    _ ≤ ∑ _i : Fin n × Bool, (1 / (m : ℝ)) ^ q := by
      refine Finset.sum_le_sum fun i _ => Real.rpow_le_rpow (abs_nonneg _) ?_ hq
      rw [chart_dist]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      cases he : e i.1 with
      | false => simp [step, he]
      | true => simpa [step, he] using square_step (x i.1) i.2
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_bool, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat,
        Real.div_rpow zero_le_one (Nat.cast_nonneg _), Real.one_rpow]
      ring

-- A half-turn can increase the sum only on the two coordinates over its axis.
private lemma chart_increment (hq : 0 ≤ q) (x y : Tor n m) (j : Fin n) :
    (∑ i, |chart (turn x j) i - chart y i| ^ q) ≤
      (∑ i, |chart x i - chart y i| ^ q) + 2 := by
  have hcount : (∑ i : Fin n × Bool, if i.1 = j then (1 : ℝ) else 0) = 2 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp
  calc
    _ ≤ ∑ i : Fin n × Bool,
        (|chart x i - chart y i| ^ q + if i.1 = j then (1 : ℝ) else 0) := by
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases h : i.1 = j
      · rw [if_pos h]
        apply le_add_of_nonneg_of_le (Real.rpow_nonneg (abs_nonneg _) _)
        simpa only [Real.one_rpow] using
          Real.rpow_le_rpow (abs_nonneg _) (chart_bound (turn x j) y i) hq
      · have hz : turn x j i.1 = x i.1 := by
          unfold turn
          rw [Pi.add_apply, Pi.smul_apply]
          simp [axis, h]
        simp [chart, hz, h]
    _ = _ := by rw [Finset.sum_add_distrib, hcount]

end

/-- The last bound telescopes to at most 2k along any path of k lazy half-turns. -/
theorem input {q : ℝ} [Fact (1 ≤ ENNReal.ofReal q)] (hq : 2 < q) {n m : ℕ} [NeZero m] :
    ∃ P : Tor n m → Source q,
      (∀ x j, 1 ≤ ‖P (turn x j) - P x‖ ^ q) ∧
      (∀ x e, ‖P (x + step m e) - P x‖ ^ q ≤ 2 * (n : ℝ) / (m : ℝ) ^ q) ∧
      (∀ x y j, ‖P (turn x j) - P y‖ ^ q ≤ ‖P x - P y‖ ^ q + 2) := by
  obtain ⟨ι, hι⟩ := fill_source hq (Fin n × Bool)
  have hq0 : 0 ≤ q := by linarith
  refine ⟨fun x => ι (chart x), ?_, ?_, ?_⟩
  · intro x j
    rw [hι]
    exact chart_far hq0 x j
  · intro x e
    rw [hι]
    exact chart_step hq0 x e
  · intro x y j
    rw [hι, hι]
    exact chart_increment hq0 x y j

end SnowGeneral
