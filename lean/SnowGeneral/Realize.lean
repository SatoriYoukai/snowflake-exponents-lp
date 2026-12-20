import SnowGeneral.Input
import SnowGeneral.Energy
import SnowGeneral.Operator

/-! Transfer the normalized square estimates to the three averaged costs. -/
open Snow
open scoped ENNReal BigOperators

namespace SnowGeneral

variable {n m : ℕ} [NeZero n]

-- The radius a measures the q-th power of the distance to a fixed base point.
-- Both possible moves at each stage increase this radius by at most two.
private theorem iterate_radius {r D : ℝ} (hr : 0 < r) (hd : 0 < D)
    (f a : Tor n m → ℝ) (ha : ∀ x, 0 ≤ a x)
    (hinc : ∀ x j, a (turn x j) ≤ a x + 2)
    (hf : ∀ x, f x ≤ D * (a x) ^ r) (k : ℕ) (y : Tor n m) :
    S^[k] f y ≤ D * (a y + 2 * (k : ℝ)) ^ r := by
  induction k generalizing y with
  | zero => simpa using hf y
  | succ k ih =>
    rw [Function.iterate_succ_apply', S]
    refine Finset.expect_le Finset.univ_nonempty fun j _ => ?_
    have hstep (z : Tor n m) (hz : a z ≤ a y + 2) :
        S^[k] f z ≤ D * (a y + 2 * (k.succ : ℝ)) ^ r := by
      apply (ih z).trans
      apply mul_le_mul_of_nonneg_left _ hd.le
      refine Real.rpow_le_rpow (add_nonneg (ha z) (by positivity)) ?_ hr.le
      rw [Nat.cast_succ]
      linarith only [hz]
    have hstay := hstep y (by linarith)
    have hmove := hstep (turn y j) (hinc y j)
    linarith only [hstay, hmove]

variable [NeZero m]

theorem realize {q r D : ℝ} [Fact (1 ≤ ENNReal.ofReal q)] (hq : 2 < q) (hr : 0 < r)
    (hd : 0 < D) (d : Source q → Source q → ℝ)
    (h : ∀ x y, (‖x - y‖ ^ q) ^ r ≤ d x y ∧ d x y ≤ D * (‖x - y‖ ^ q) ^ r) :
    ∃ P : Tor n m → Source q,
      (1 ≤ half (fun x y => d (P x) (P y))) ∧
      (micro (fun x y => d (P x) (P y)) ≤ D * (2 * (n : ℝ) / (m : ℝ) ^ q) ^ r) ∧
      ∀ k : ℕ, walk k (fun x y => d (P x) (P y)) ≤ D * (2 * (k : ℝ)) ^ r := by
  obtain ⟨P, hfar, hstep, hinc⟩ := input (n := n) (m := m) hq
  refine ⟨P, ?_, ?_, ?_⟩
  · unfold half
    refine Finset.le_expect Finset.univ_nonempty fun x _ =>
      Finset.le_expect Finset.univ_nonempty fun j _ => ?_
    apply le_trans _ (h (P (turn x j)) (P x)).1
    simpa only [Real.one_rpow] using Real.rpow_le_rpow zero_le_one (hfar x j) hr.le
  · unfold micro
    refine Finset.expect_le Finset.univ_nonempty fun x _ =>
      Finset.expect_le Finset.univ_nonempty fun j _ =>
      Finset.expect_le Finset.univ_nonempty fun e _ => ?_
    have he : eraseStep m j e = step m (fun i => if i = j then false else e i) := by
      funext i
      by_cases hi : i = j <;> simp [eraseStep, step, hi]
    rw [he]
    apply (h _ _).2.trans
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) q) (hstep x _) hr.le) hd.le
  · intro k
    unfold walk
    refine Finset.expect_le Finset.univ_nonempty fun x _ => ?_
    have hk := iterate_radius hr hd (fun y => d (P y) (P x))
      (fun y => ‖P y - P x‖ ^ q) (fun _ => Real.rpow_nonneg (norm_nonneg _) _)
      (fun y j => hinc y x j) (fun y => (h (P y) (P x)).2) k x
    have hq0 : q ≠ 0 := by linarith
    simpa only [sub_self, norm_zero, Real.zero_rpow hq0, zero_add] using hk

end SnowGeneral
