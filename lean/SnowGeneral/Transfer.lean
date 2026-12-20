import SnowGeneral.Basic

/-! Transfer of linear inequalities for finite distance matrices to real Lᵖ spaces. -/
open MeasureTheory
open scoped BigOperators ENNReal

namespace SnowGeneral

/-- Integrate the scalar inequality on representatives. The space of distance
matrices is finite dimensional, so every linear functional commutes with this
integral. No finiteness assumption on the measure is needed. -/
theorem transfer {p : ℝ} (hp : 2 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {T : Type} [Fintype T]
    (A : (T → T → ℝ) →ₗ[ℝ] ℝ)
    (hA : ∀ f : T → ℝ, 0 ≤ A (fun x y => |f x - f y| ^ p))
    (F : T → Target p μ) : 0 ≤ A (fun x y => ‖F x - F y‖ ^ p) := by
  have hp' : 0 < p := lt_trans (by norm_num) hp
  have hp₀ : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp').ne'
  let G : Ω → T → T → ℝ := fun ω x y => |F x ω - F y ω| ^ p
  have hm (x y : T) := (Lp.memLp (F x)).sub (Lp.memLp (F y))
  have hentry (x y : T) : Integrable (fun ω => G ω x y) μ := by
    simpa only [G, ENNReal.toReal_ofReal hp'.le, Pi.sub_apply, Real.norm_eq_abs] using
      (hm x y).integrable_norm_rpow hp₀ ENNReal.ofReal_ne_top
  have hrow (x : T) : Integrable (fun ω => G ω x) μ :=
    integrable_pi_iff.mpr (hentry x)
  have hG : Integrable G μ := integrable_pi_iff.mpr hrow
  have hmatrix : (∫ ω, G ω ∂μ) = fun x y => ‖F x - F y‖ ^ p := by
    funext x y
    rw [eval_integral (f := G) hrow x,
      eval_integral (f := fun ω => G ω x) (hentry x) y,
      Lp.norm_def, eLpNorm_congr_ae (Lp.coeFn_sub (F x) (F y)),
      toReal_eLpNorm (hm x y).1,
      lpNorm_eq_integral_norm_rpow_toReal hp₀ ENNReal.ofReal_ne_top (hm x y).1,
      ENNReal.toReal_ofReal hp'.le, Real.rpow_inv_rpow _ hp'.ne']
    · simp only [G, Pi.sub_apply, Real.norm_eq_abs]
    · exact integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
  rw [← hmatrix]
  calc
    0 ≤ ∫ ω, A (G ω) ∂μ := integral_nonneg fun ω => hA (fun x => F x ω)
    _ = A (∫ ω, G ω ∂μ) := (LinearMap.toContinuousLinearMap A).integral_comp_comm hG

end SnowGeneral
