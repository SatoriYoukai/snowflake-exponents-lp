import SnowGeneral.Transfer
import SnowGeneral.Energy
import SnowGeneral.Iterate

/-! Lift the scalar torus estimate to maps into a real Lᵖ space. -/
open Snow MeasureTheory
open scoped BigOperators ENNReal

namespace SnowGeneral
variable {n m : ℕ}

private theorem iterate_add (k : ℕ) (f g : Tor n m → ℝ) :
    S^[k] (fun x => f x + g x) = fun x => S^[k] f x + S^[k] g x := by
  have h := I_sub k f (fun x => -1 * g x)
  rw [I_mul] at h
  simpa only [neg_one_mul, sub_neg_eq_add] using h

private noncomputable def energyGap [NeZero m] (a b c : ℝ) (k : ℕ) :
    Mat n m →ₗ[ℝ] ℝ where
  toFun d := est a b c k d - half d
  map_add' := by
    intro d e
    simp only [est, walk, micro, half, Pi.add_apply, iterate_add, Finset.expect_add_distrib]
    ring
  map_smul' := by
    intro r d
    simp only [est, walk, micro, half, Pi.smul_apply, RingHom.id_apply, smul_eq_mul,
      I_mul, ← Finset.mul_expect]
    ring

theorem lift_energy {p : ℝ} (hp : 2 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [NeZero m]
    {a b c : ℝ} {k : ℕ}
    (h : ∀ f : Tor n m → ℝ, half (power p f) ≤ est a b c k (power p f))
    (F : Tor n m → Target p μ) :
    half (fun x y => ‖F x - F y‖ ^ p) ≤ est a b c k (fun x y => ‖F x - F y‖ ^ p) := by
  apply sub_nonneg.mp
  exact transfer hp (energyGap (n := n) (m := m) a b c k) (fun f => sub_nonneg.mpr (h f)) F

end SnowGeneral
