import Snow.Basic

/-! Coordinate identities and finite restrictions in real ℓ⁴. -/
noncomputable section
open Filter
open scoped BigOperators Topology

namespace Snow

theorem infinite_X : ¬ FiniteDimensional ℝ X := by
  intro h
  let v : ℕ → X := fun i => lp.single (E := fun _ : ℕ => ℝ) 4 i 1
  apply Module.Finite.not_linearIndependent_of_infinite (R := ℝ) v
  refine linearIndependent_iff'.2 ?_
  intro s c hc i hi
  have hcoord := congrArg (fun z : X => z i) hc
  simp only [lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply,
    lp.coeFn_zero, Pi.zero_apply, v] at hcoord
  rw [Finset.sum_eq_single_of_mem i hi] at hcoord
  · simpa only [lp.single_apply_self, smul_eq_mul, mul_one] using hcoord
  · intro j _ hji
    rw [lp.single_apply_ne _ _ _ hji.symm, smul_zero]

theorem hasSum_X (z : X) : HasSum (fun a : ℕ => (z a) ^ 4) (‖z‖ ^ 4) := by
  have h4 : Even (4 : ℕ) := ⟨2, rfl⟩
  simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat, Real.norm_eq_abs, h4.pow_abs]
    using lp.hasSum_norm (by norm_num) z

private theorem eventually_half_X (z : X) :
    ∀ᶠ s : Finset ℕ in atTop, ‖z‖ ^ 4 ≤ 2 * ∑ a ∈ s, (z a) ^ 4 := by
  by_cases hz : z = 0
  · subst z
    exact Eventually.of_forall fun s => by simp
  have hpos : 0 < ‖z‖ ^ 4 := pow_pos (norm_pos_iff.mpr hz) _
  have ht : Tendsto (fun s : Finset ℕ => ∑ a ∈ s, (z a) ^ 4) atTop (𝓝 (‖z‖ ^ 4)) :=
    hasSum_X z
  filter_upwards [ht.eventually (lt_mem_nhds (half_lt_self hpos))] with s hs
  change ‖z‖ ^ 4 / 2 < ∑ a ∈ s, (z a) ^ 4 at hs
  linarith

/-- A single finite coordinate set captures at least half of every pair's fourth power. -/
theorem truncate_X {T : Type} [Fintype T] (F : T → X) :
    ∃ s : Finset ℕ, ∀ x y : T,
      ‖F x - F y‖ ^ 4 ≤ 2 * ∑ a ∈ s, (F x a - F y a) ^ 4 ∧
      (∑ a ∈ s, (F x a - F y a) ^ 4) ≤ ‖F x - F y‖ ^ 4 := by
  have he : ∀ᶠ s : Finset ℕ in atTop, ∀ x y : T,
      ‖F x - F y‖ ^ 4 ≤ 2 * ∑ a ∈ s, (F x a - F y a) ^ 4 :=
    eventually_all.2 fun x => eventually_all.2 fun y => eventually_half_X (F x - F y)
  obtain ⟨s, hs⟩ := he.exists
  refine ⟨s, fun x y => ⟨hs x y, ?_⟩⟩
  exact sum_le_hasSum s (fun _ _ => by positivity) (hasSum_X (F x - F y))

/-- Realize any finite family of coordinates in ℓ⁴ by extension by zero. -/
theorem fill_X (I : Type) [Fintype I] :
    ∃ ι : (I → ℝ) → X, ∀ x y, ‖ι x - ι y‖ ^ 4 = ∑ i, (x i - y i) ^ 4 := by
  obtain ⟨e⟩ := nonempty_embedding_nat I
  let u (x : I → ℝ) := Function.extend e x (0 : ℕ → ℝ)
  have hout (x : I → ℝ) (a : ℕ) (ha : a ∉ Set.range e) : u x a = 0 :=
    Function.extend_apply' x (0 : ℕ → ℝ) a ha
  have hu (x : I → ℝ) : Memℓp (u x) 4 := by
    refine (memℓp_zero ?_).of_exponent_ge zero_le
    refine (Set.finite_range e).subset ?_
    intro a ha
    by_contra h
    exact ha (hout x a h)
  let ι : (I → ℝ) → X := fun x => ⟨u x, hu x⟩
  refine ⟨ι, fun x y => (hasSum_X (ι x - ι y)).unique ?_⟩
  change HasSum (fun a => (u x a - u y a) ^ 4) _
  rw [← e.injective.hasSum_iff]
  · change HasSum (fun i => (u x (e i) - u y (e i)) ^ 4) _
    simpa only [u, e.injective.extend_apply] using
      (hasSum_fintype (fun i => (x i - y i) ^ 4))
  · intro a ha
    simp [hout x a ha, hout y a ha]

end Snow
