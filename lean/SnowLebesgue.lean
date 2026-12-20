import SnowGeneral

/-! The sequence obstruction implies the same lower bound for a Lebesgue source. -/
noncomputable section
open MeasureTheory SnowGeneral
open scoped ENNReal

namespace SnowLebesgue

/-- The real function space on the real line with Lebesgue measure. -/
abbrev Line (q : ℝ) : Type := Target q (volume : Measure ℝ)

/-- The sequence values occupy successive unit intervals on the positive half-line. -/
def stair (f : ℕ → ℝ) (t : ℝ) : ℝ := if 0 ≤ t then f ⌊t⌋₊ else 0

private theorem stair_measurable (f : ℕ → ℝ) : Measurable (stair f) := by
  exact ((measurable_of_countable f).comp Nat.measurable_floor).indicator
    (measurableSet_Ici (a := (0:ℝ)))

private theorem stair_integral {q : ℝ} (hq : 0 < q) (f : ℕ → ℝ) :
    (∫⁻ t : ℝ, ‖stair f t‖ₑ ^ q) = ∑' n, ENNReal.ofReal (|f n| ^ q) := by
  let P (n : ℕ) := Set.Ico (n : ℝ) ((n : ℝ) + 1)
  let g (n : ℕ) := (P n).indicator (fun _ : ℝ => ENNReal.ofReal (|f n| ^ q))
  have hP (n : ℕ) : MeasurableSet (P n) := measurableSet_Ico
  have hg (n : ℕ) : Measurable (g n) := measurable_const.indicator (hP n)
  have point (t : ℝ) : ‖stair f t‖ₑ ^ q = ∑' n, g n t := by
    by_cases ht : 0 ≤ t
    · have iffP (n : ℕ) : t ∈ P n ↔ ⌊t⌋₊ = n := (Nat.floor_eq_iff ht).symm
      rw [tsum_eq_single ⌊t⌋₊]
      · rw [show g ⌊t⌋₊ t = ENNReal.ofReal (|f ⌊t⌋₊| ^ q) from
            Set.indicator_of_mem ((iffP _).mpr rfl) _,
          stair, if_pos ht, Real.enorm_eq_ofReal_abs,
          ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq.le]
      · exact fun n hn => Set.indicator_of_notMem (fun h => hn ((iffP n).mp h).symm) _
    · have zero (n : ℕ) : g n t = 0 := by
        apply Set.indicator_of_notMem
        intro h
        exact ht ((Nat.cast_nonneg n).trans h.1)
      simp only [stair, if_neg ht, enorm_zero, ENNReal.zero_rpow_of_pos hq, zero, tsum_zero]
  simp_rw [point]
  rw [lintegral_tsum (fun n => (hg n).aemeasurable)]
  refine tsum_congr fun n => ?_
  unfold g
  rw [lintegral_indicator (hP n), setLIntegral_const]
  simp [P, Real.volume_Ico]

private theorem stair_norm {q : ℝ} [Fact (1 ≤ ENNReal.ofReal q)] (hq : 0 < q) (z : Source q) :
    eLpNorm (stair z) (ENNReal.ofReal q) (volume : Measure ℝ) = ENNReal.ofReal ‖z‖ := by
  have hq' : 0 < (ENNReal.ofReal q).toReal := by
    simpa only [ENNReal.toReal_ofReal hq.le] using hq
  have hs : HasSum (fun n : ℕ => |z n| ^ q) (‖z‖ ^ q) := by
    simpa only [ENNReal.toReal_ofReal hq.le, Real.norm_eq_abs] using lp.hasSum_norm hq' z
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hq).ne'
    ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hq.le, stair_integral hq,
    ← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs.summable, hs.tsum_eq,
    ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg z) hq.le, one_div,
    ENNReal.rpow_rpow_inv hq.ne']

private theorem exponent_fact {q : ℝ} (hq : 1 ≤ q) : Fact (1 ≤ ENNReal.ofReal q) := by
  constructor
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal hq

/-- The unit-interval embedding is isometric for every finite real exponent q ≥ 1. -/
theorem sequence_isometry {q : ℝ} (hq : 1 ≤ q) :
    letI : Fact (1 ≤ ENNReal.ofReal q) := exponent_fact hq
    ∃ J : Source q → Line q, Isometry J := by
  have : Fact (1 ≤ ENNReal.ofReal q) := exponent_fact hq
  have hq0 := zero_lt_one.trans_le hq
  have hm (x : Source q) : MemLp (stair x) (ENNReal.ofReal q) (volume : Measure ℝ) :=
    ⟨(stair_measurable x).aestronglyMeasurable,
      (stair_norm hq0 x).trans_lt ENNReal.ofReal_lt_top⟩
  let J (x : Source q) : Line q := (hm x).toLp (stair x)
  refine ⟨J, isometry_iff_dist_eq.mpr ?_⟩
  intro x y
  have hsub : stair x - stair y = stair (x-y : Source q) := by
    funext t
    by_cases ht : 0 ≤ t <;> simp [stair, ht]
  rw [dist_eq_norm, dist_eq_norm]
  unfold J
  rw [← MemLp.toLp_sub (hm x) (hm y), Lp.norm_toLp, hsub, stair_norm hq0 (x-y),
    ENNReal.toReal_ofReal (norm_nonneg _)]

/-- No normalized embedding of the strict subcritical snowflake of real Lᵠ(ℝ)
into real Lᵖ over any measure space. -/
theorem theorem_one_line {q p α : ℝ} (hq : 2 < q) (hqp : q ≤ p) (ha : 0 < α)
    (ha' : α < q / p) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) :
    letI : Fact (1 ≤ ENNReal.ofReal q) := exponent_fact (by linarith)
    letI : Fact (1 ≤ ENNReal.ofReal p) := exponent_fact (by linarith)
    ∀ D : ℝ, 1 ≤ D → ∀ f : Line q → Target p μ, ∃ x y : Line q, x ≠ y ∧
      (‖f x - f y‖ < ‖x - y‖ ^ α ∨ ‖f x - f y‖ > D * ‖x - y‖ ^ α) := by
  have hq1 : 1 ≤ q := by linarith
  have : Fact (1 ≤ ENNReal.ofReal q) := exponent_fact hq1
  have : Fact (1 ≤ ENNReal.ofReal p) := exponent_fact (hq1.trans hqp)
  intro D hD f
  obtain ⟨J,hJ⟩ := sequence_isometry hq1
  obtain ⟨x,y,hxy,hbad⟩ := theorem_one hq hqp ha ha' μ D hD (fun z => f (J z))
  have hd := hJ.dist_eq x y
  rw [dist_eq_norm, dist_eq_norm] at hd
  refine ⟨J x, J y, hJ.injective.ne hxy, ?_⟩
  rw [hd]
  exact hbad

end SnowLebesgue
