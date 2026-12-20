import SnowGeneral.Operator

/-! Iteration of the lazy coordinate walk. -/
open Snow
open scoped BigOperators

namespace SnowGeneral

variable {n m : ℕ}

theorem I_mono (k : ℕ) {f g : Tor n m → ℝ} (h : ∀ x, f x ≤ g x) (x : Tor n m) :
    S^[k] f x ≤ S^[k] g x := by
  induction k generalizing x with
  | zero => exact h x
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact S_mono ih x

theorem I_sub (k : ℕ) (f g : Tor n m → ℝ) :
    S^[k] (fun x => f x - g x) = fun x => S^[k] f x - S^[k] g x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply', ih]
    exact S_sub _ _

theorem I_mul (k : ℕ) (c : ℝ) (f : Tor n m → ℝ) :
    S^[k] (fun x => c * f x) = fun x => c * S^[k] f x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply', ih]
    exact S_mul _ _

theorem I_const [NeZero n] (k : ℕ) (c : ℝ) :
    S^[k] (fun _ : Tor n m => c) = fun _ => c := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, S_const]

theorem I_shift (k : ℕ) (f : Tor n m → ℝ) (z : Tor n m) :
    S^[k] (fun x => f (x + z)) = fun x => S^[k] f (x + z) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply', ih]
    exact S_shift _ _

theorem I_Jensen [NeZero n] {p : ℝ} (k : ℕ) (hp : 1 ≤ p) (f : Tor n m → ℝ) (x : Tor n m) :
    |S^[k] f x| ^ p ≤ S^[k] (fun y => |f y| ^ p) x := by
  induction k generalizing x with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (S_Jensen hp (S^[k] f) x).trans (S_mono ih x)

theorem I_mean [NeZero n] [NeZero m] (k : ℕ) (f : Tor n m → ℝ) :
    (𝔼 x, S^[k] f x) = 𝔼 x, f x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', S_mean, ih]

end SnowGeneral
