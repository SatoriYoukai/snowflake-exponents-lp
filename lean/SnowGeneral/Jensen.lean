import SnowGeneral.Basic

/-! Power means for uniform averages on nonempty finite types. -/
open scoped BigOperators

namespace SnowGeneral

private theorem mean_rpow {p : ℝ} (hp : 1 ≤ p) {I : Type} [Fintype I] [Nonempty I]
    (f : I → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (𝔼 i, f i) ^ p ≤ 𝔼 i, (f i) ^ p := by
  have hcard : (Fintype.card I : ℝ) ≠ 0 := by positivity
  have hw : (∑ _i : I, (Fintype.card I : ℝ)⁻¹) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hcard]
  simpa only [Fintype.expect_eq_sum_div_card, div_eq_inv_mul, ← Finset.mul_sum] using
    Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ
      (fun _ : I => (Fintype.card I : ℝ)⁻¹) f (fun _ _ => by positivity)
      hw (fun i _ => hf i) hp

theorem jensen {p : ℝ} (hp : 1 ≤ p) {I : Type} [Fintype I] [Nonempty I] (f : I → ℝ) :
    |𝔼 i, f i| ^ p ≤ 𝔼 i, |f i| ^ p := by
  refine le_trans ?_ (mean_rpow hp (fun i => |f i|) (fun _ => abs_nonneg _))
  exact Real.rpow_le_rpow (abs_nonneg _) (Finset.abs_expect_le Finset.univ f)
    (zero_le_one.trans hp)

theorem lyapunov {p : ℝ} (hp : 2 < p) {I : Type} [Fintype I] [Nonempty I] (f : I → ℝ) :
    (𝔼 i, (f i) ^ 2) ^ (p / 2) ≤ 𝔼 i, |f i| ^ p := by
  have hp' : 1 ≤ p / 2 := by linarith
  refine (mean_rpow hp' (fun i => (f i) ^ 2) (fun _ => sq_nonneg _)).trans_eq ?_
  apply Finset.expect_congr rfl
  intro i _
  rw [← sq_abs (f i), ← Real.rpow_two, ← Real.rpow_mul (abs_nonneg (f i)),
    show (2 : ℝ) * (p / 2) = p by ring]

end SnowGeneral
