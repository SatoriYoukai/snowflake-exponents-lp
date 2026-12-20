import SnowGeneral.Basic

/-! The signed power map. Both estimates use the increments of the positive
and negative parts, so the derivative bound only concerns nonnegative inputs. -/

noncomputable section
open Snow
open scoped BigOperators

namespace SnowGeneral

def M (p s : ℝ) : ℝ := (max s 0) ^ (p / 2) - (max (-s) 0) ^ (p / 2)
def mazurLo (p : ℝ) : ℝ := ((2 : ℝ) ^ (p / 2)) ^ 2
def mazurHi (p : ℝ) : ℝ := p ^ 2 * (4 : ℝ) ^ (p / 2 - 1)

theorem mazurLo_pos {p : ℝ} (_hp : 2 < p) : 0 < mazurLo p := by
  unfold mazurLo
  positivity

theorem mazurHi_pos {p : ℝ} (hp : 2 < p) : 0 < mazurHi p := by
  have : 0 < p := by linarith
  unfold mazurHi
  positivity

theorem mazur_measurable (p : ℝ) : Measurable (M p) := by
  unfold M
  fun_prop

private theorem half_power_sq (p : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (p / 2)) ^ 2 = x ^ p := by
  rw [← Real.rpow_mul_natCast hx, show p / 2 * (↑(2 : ℕ) : ℝ) = p by push_cast; ring]

theorem mazur_sq {p : ℝ} (hp : 2 < p) (s : ℝ) : (M p s) ^ 2 = |s| ^ p := by
  have hz : (0 : ℝ) ^ (p / 2) = 0 := Real.zero_rpow (by linarith)
  unfold M
  rcases le_total 0 s with hs | hs
  · rw [max_eq_left hs, max_eq_right (neg_nonpos.mpr hs), hz, sub_zero,
      abs_of_nonneg hs, half_power_sq p hs]
  · rw [max_eq_right hs, max_eq_left (neg_nonneg.mpr hs), hz, zero_sub, neg_sq,
      abs_of_nonpos hs, half_power_sq p (neg_nonneg.mpr hs)]

private theorem power_increment {q a b R : ℝ} (hq : 1 ≤ q)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ R) :
    (b - a) ^ q ≤ b ^ q - a ^ q ∧ b ^ q - a ^ q ≤ q * R ^ (q - 1) * (b - a) := by
  constructor
  · have h := Real.add_rpow_le_rpow_add (sub_nonneg.mpr hab) ha hq
    rw [sub_add_cancel] at h
    exact le_sub_iff_add_le.mpr h
  · have hd := Real.differentiable_rpow_const hq
    refine (convex_Icc (0 : ℝ) R).image_sub_le_mul_sub_of_deriv_le
      hd.continuous.continuousOn hd.differentiableOn ?_
      a ⟨ha, hab.trans hb⟩ b ⟨ha.trans hab, hb⟩ hab
    intro x hx
    have hx' : x ∈ Set.Icc (0 : ℝ) R := interior_subset hx
    rw [Real.deriv_rpow_const]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx'.1 hx'.2 (sub_nonneg.mpr hq))
      (zero_le_one.trans hq)

private theorem signed_increment {p s t R : ℝ} (hp : 2 < p) (hst : t ≤ s)
    (hs : |s| ≤ R) (ht : |t| ≤ R) :
    (s - t) ^ (p / 2) ≤ 2 ^ (p / 2) * (M p s - M p t) ∧
      M p s - M p t ≤ p / 2 * R ^ (p / 2 - 1) * (s - t) := by
  have hq : 1 ≤ p / 2 := by linarith
  have hR := (abs_nonneg s).trans hs
  have ha : max t 0 ≤ max s 0 := max_le_max hst le_rfl
  have hb : max (-s) 0 ≤ max (-t) 0 := max_le_max (neg_le_neg hst) le_rfl
  obtain ⟨h₁, h₂⟩ := power_increment hq (le_max_right _ _) ha
    (max_le ((le_abs_self s).trans hs) hR)
  obtain ⟨h₃, h₄⟩ := power_increment hq (le_max_right _ _) hb
    (max_le ((neg_le_abs t).trans ht) hR)
  let u := max s 0 - max t 0
  let v := max (-t) 0 - max (-s) 0
  have hu : 0 ≤ u := sub_nonneg.mpr ha
  have hv : 0 ≤ v := sub_nonneg.mpr hb
  have huv : s - t = u + v := by
    unfold u v
    linarith only [max_zero_sub_eq_self s, max_zero_sub_eq_self t]
  unfold M
  constructor
  · calc
      (s - t) ^ (p / 2) ≤ (2 * max u v) ^ (p / 2) := by
        refine Real.rpow_le_rpow (sub_nonneg.mpr hst) ?_ (zero_le_one.trans hq)
        linarith only [huv, le_max_left u v, le_max_right u v]
      _ = 2 ^ (p / 2) * (max u v) ^ (p / 2) :=
        Real.mul_rpow (by norm_num) (hu.trans (le_max_left _ _))
      _ ≤ 2 ^ (p / 2) * (u ^ (p / 2) + v ^ (p / 2)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rcases le_total u v with h | h
        · rw [max_eq_right h]
          exact le_add_of_nonneg_left (Real.rpow_nonneg hu _)
        · rw [max_eq_left h]
          exact le_add_of_nonneg_right (Real.rpow_nonneg hv _)
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        unfold u v
        linarith only [h₁, h₃]
  · rw [huv]
    unfold u v
    linarith only [h₂, h₄]

private theorem signed_abs {p s t R : ℝ} (hp : 2 < p)
    (hs : |s| ≤ R) (ht : |t| ≤ R) :
    |s - t| ^ (p / 2) ≤ 2 ^ (p / 2) * |M p s - M p t| ∧
      |M p s - M p t| ≤ p / 2 * R ^ (p / 2 - 1) * |s - t| := by
  have aux {x y : ℝ} (h : y ≤ x) (hx : |x| ≤ R) (hy : |y| ≤ R) :
      |x - y| ^ (p / 2) ≤ 2 ^ (p / 2) * |M p x - M p y| ∧
        |M p x - M p y| ≤ p / 2 * R ^ (p / 2 - 1) * |x - y| := by
    obtain ⟨hl, hu⟩ := signed_increment hp h hx hy
    have hn : 0 ≤ M p x - M p y := by
      have h₀ := (Real.rpow_nonneg (sub_nonneg.mpr h) _).trans hl
      exact nonneg_of_mul_nonneg_right h₀ (by positivity)
    rw [abs_of_nonneg (sub_nonneg.mpr h), abs_of_nonneg hn]
    exact ⟨hl, hu⟩
  rcases le_total t s with h | h
  · exact aux h hs ht
  · rw [abs_sub_comm s t, abs_sub_comm (M p s) (M p t)]
    exact aux h ht hs

theorem mazur_lo {p : ℝ} (hp : 2 < p) (s t : ℝ) :
    |s - t| ^ p ≤ mazurLo p * (M p s - M p t) ^ 2 := by
  have h := (signed_abs hp (le_max_left |s| |t|) (le_max_right |s| |t|)).1
  have h' := pow_le_pow_left₀ (Real.rpow_nonneg (abs_nonneg _) _) h 2
  rw [half_power_sq p (abs_nonneg _), mul_pow, sq_abs] at h'
  exact h'

private theorem scale_factor {p T : ℝ} (hp : 2 < p) (hT : 0 ≤ T) :
    (p / 2 * (2 * Real.sqrt T) ^ (p / 2 - 1)) ^ 2 * 4 * T = mazurHi p * T ^ (p / 2) := by
  have hR : 0 ≤ 2 * Real.sqrt T := by positivity
  have hsq : (2 * Real.sqrt T) ^ 2 = 4 * T := by
    rw [mul_pow, Real.sq_sqrt hT]
    ring
  have ht : T ^ (p / 2 - 1) * T = T ^ (p / 2) := by
    rw [← Real.rpow_add_one' hT (by linarith : p / 2 - 1 + 1 ≠ 0), sub_add_cancel]
  unfold mazurHi
  rw [mul_pow, ← Real.rpow_mul_natCast hR, mul_comm (p / 2 - 1),
    Real.rpow_natCast_mul hR, hsq, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hT, ← ht]
  ring

theorem mazur_hi {p : ℝ} (hp : 2 < p) {n : ℕ} (h : ℝ) (b : Fin n → ℝ) (T : ℝ)
    (hh : h ^ 2 ≤ T) (hb : (∑ j, (b j) ^ 2) ≤ T) :
    (∑ j, (M p (h + b j) - M p (h - b j)) ^ 2) ≤ mazurHi p * T ^ (p / 2) := by
  let K := p / 2 * (2 * Real.sqrt T) ^ (p / 2 - 1)
  calc
    _ ≤ ∑ j, K ^ 2 * 4 * (b j) ^ 2 := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hjT : (b j) ^ 2 ≤ T :=
        (Finset.single_le_sum (f := fun i => (b i) ^ 2) (fun i _ => sq_nonneg (b i)) hj).trans hb
      have hu : |h + b j| ≤ 2 * Real.sqrt T := by
        linarith only [abs_add_le h (b j), Real.abs_le_sqrt hh, Real.abs_le_sqrt hjT]
      have hv : |h - b j| ≤ 2 * Real.sqrt T := by
        rw [sub_eq_add_neg]
        have hneg := abs_add_le h (-b j)
        rw [abs_neg] at hneg
        linarith only [hneg, Real.abs_le_sqrt hh, Real.abs_le_sqrt hjT]
      have hd := pow_le_pow_left₀ (abs_nonneg _) (signed_abs hp hu hv).2 2
      rw [sq_abs, mul_pow, sq_abs] at hd
      unfold K
      linarith only [hd]
    _ = K ^ 2 * 4 * ∑ j, (b j) ^ 2 := by rw [Finset.mul_sum]
    _ ≤ K ^ 2 * 4 * T := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := scale_factor hp ((sq_nonneg h).trans hh)

end SnowGeneral
