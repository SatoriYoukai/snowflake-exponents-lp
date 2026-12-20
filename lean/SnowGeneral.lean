import SnowGeneral.Scalar
import SnowGeneral.Lift
import SnowGeneral.Param
import SnowGeneral.Realize
import SnowGeneral.Statement

/-! Theorem 1. An obstruction for the real sequence space into an arbitrary real Lᵖ. -/
open Snow MeasureTheory
open scoped ENNReal
namespace SnowGeneral

theorem obstruction {q p r : ℝ} (hq : 2 < q) (hp : 2 < p) (hr : 0 < r) (hr1 : r < 1)
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal p)]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (D : ℝ) (hd : 0 < D) (f : Source q → Target p μ) :
    ¬ (∀ x y, (‖x-y‖ ^ q)^r ≤ ‖f x - f y‖ ^ p ∧
        ‖f x - f y‖ ^ p ≤ D * (‖x-y‖ ^ q)^r) := by
  intro h
  have ha : 0 < lowC p := by unfold lowC; positivity
  have hb : 0 < faceC p := mul_pos (by positivity) (torusC_pos hp)
  have hc : 0 < stepC p := by unfold stepC; positivity
  obtain ⟨k,n,m,hn,hm,hsmall⟩ := parameters hq hr hr1 ha hb hc hd
  have : NeZero n := ⟨hn.ne'⟩
  have : NeZero m := ⟨hm.ne'⟩
  obtain ⟨P,hhalf,hmicro,hwalk⟩ := realize (n := n) (m := m) hq hr hd
    (fun x y => ‖f x - f y‖ ^ p) h
  have hl := lift_energy hp (scalar hp k) (fun x => f (P x))
  apply (not_le.mpr hsmall)
  refine hhalf.trans (hl.trans ?_)
  unfold est
  have hw := hwalk (k+1)
  rw [Nat.cast_add, Nat.cast_one] at hw
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hw (by positivity))
    (mul_le_mul_of_nonneg_left (hwalk k) (by positivity)))
    (mul_le_mul_of_nonneg_left hmicro hc.le)

private theorem exponent_fact {s : ℝ} (hs : 2 < s) : Fact (1 ≤ ENNReal.ofReal s) := by
  constructor
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- For every measure, every finite distortion and every map, some pair
violates the normalized snowflake bounds. The exponents are arbitrary reals. -/
theorem theorem_one {q p α : ℝ} (hq : 2 < q) (hqp : q ≤ p) (ha : 0 < α)
    (ha' : α < q / p) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) :
    letI : Fact (1 ≤ ENNReal.ofReal q) := exponent_fact hq
    letI : Fact (1 ≤ ENNReal.ofReal p) := exponent_fact (hq.trans_le hqp)
    ∀ D : ℝ, 1 ≤ D → ∀ f : Source q → Target p μ, ∃ x y : Source q, x ≠ y ∧
      (‖f x - f y‖ < ‖x - y‖ ^ α ∨ ‖f x - f y‖ > D * ‖x - y‖ ^ α) := by
  have : Fact (1 ≤ ENNReal.ofReal q) := exponent_fact hq
  have : Fact (1 ≤ ENNReal.ofReal p) := exponent_fact (hq.trans_le hqp)
  have hq0 : 0 < q := by linarith
  have hp0 : 0 < p := hq0.trans_le hqp
  have hr : 0 < α * p / q := by positivity
  have hr1 : α * p / q < 1 := (div_lt_one hq0).mpr ((lt_div_iff₀ hp0).mp ha')
  exact general_of_bad hq hqp ha ha' μ (obstruction hq (hq.trans_le hqp) hr hr1)

end SnowGeneral
