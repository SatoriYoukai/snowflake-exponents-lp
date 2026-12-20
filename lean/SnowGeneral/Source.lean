import SnowGeneral.Basic

/-! Finite coordinate spaces inside real ℓq. -/
noncomputable section
open Snow
open scoped ENNReal BigOperators

namespace SnowGeneral

private theorem hasSum_source {q : ℝ} (hq : 0 < q) (z : Source q) :
    HasSum (fun a : ℕ => |z a| ^ q) (‖z‖ ^ q) := by
  have hp : 0 < (ENNReal.ofReal q).toReal := by
    simpa only [ENNReal.toReal_ofReal hq.le] using hq
  simpa only [ENNReal.toReal_ofReal hq.le, Real.norm_eq_abs] using lp.hasSum_norm hp z

/-- Extend a finite vector by zero along an injection of its coordinates into ℕ. -/
theorem fill_source {q : ℝ} [Fact (1 ≤ ENNReal.ofReal q)] (hq : 2 < q)
    (I : Type) [Fintype I] :
    ∃ ι : (I → ℝ) → Source q, ∀ x y, ‖ι x - ι y‖ ^ q = ∑ i, |x i - y i| ^ q := by
  have hq0 : 0 < q := lt_trans (by norm_num) hq
  obtain ⟨e⟩ := nonempty_embedding_nat I
  let u (x : I → ℝ) := Function.extend e x (0 : ℕ → ℝ)
  have hout (x : I → ℝ) (a : ℕ) (ha : a ∉ Set.range e) : u x a = 0 :=
    Function.extend_apply' x (0 : ℕ → ℝ) a ha
  have hu (x : I → ℝ) : Memℓp (u x) (ENNReal.ofReal q) := by
    refine (memℓp_zero ?_).of_exponent_ge zero_le
    refine (Set.finite_range e).subset ?_
    intro a ha
    by_contra h
    exact ha (hout x a h)
  let ι : (I → ℝ) → Source q := fun x => ⟨u x, hu x⟩
  refine ⟨ι, fun x y => (hasSum_source hq0 (ι x - ι y)).unique ?_⟩
  change HasSum (fun a => |u x a - u y a| ^ q) _
  rw [← e.injective.hasSum_iff]
  · change HasSum (fun i => |u x (e i) - u y (e i)| ^ q) _
    simpa only [u, e.injective.extend_apply] using
      (hasSum_fintype (fun i => |x i - y i| ^ q))
  · intro a ha
    simp [hout x a ha, hout y a ha, Real.zero_rpow hq0.ne']

end SnowGeneral
