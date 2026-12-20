import SnowGeneral.Jensen

/-! Positivity, linearity and averaging properties of the lazy coordinate walk. -/
open Snow
open scoped BigOperators

namespace SnowGeneral

variable {n m : ℕ}

theorem S_mono {f g : Tor n m → ℝ} (h : ∀ x, f x ≤ g x) (x : Tor n m) :
    S f x ≤ S g x := by
  unfold S
  exact Finset.expect_le_expect fun j _ =>
    div_le_div_of_nonneg_right (add_le_add (h x) (h (turn x j))) (by norm_num)

theorem S_sub (f g : Tor n m → ℝ) :
    S (fun x => f x - g x) = fun x => S f x - S g x := by
  funext x
  unfold S
  rw [← Finset.expect_sub_distrib]
  apply Finset.expect_congr rfl
  intro j _
  ring

theorem S_mul (c : ℝ) (f : Tor n m → ℝ) :
    S (fun x => c * f x) = fun x => c * S f x := by
  funext x
  unfold S
  rw [Finset.mul_expect]
  apply Finset.expect_congr rfl
  intro j _
  ring

theorem S_const [NeZero n] (c : ℝ) : S (fun _ : Tor n m => c) = fun _ => c := by
  funext x
  unfold S
  rw [Fintype.expect_const]
  ring

theorem S_shift (f : Tor n m → ℝ) (z : Tor n m) :
    S (fun x => f (x + z)) = fun x => S f (x + z) := by
  funext x
  unfold S
  apply Finset.expect_congr rfl
  intro j _
  simp only [turn, add_right_comm x ((2*m) • axis m j) z]

theorem S_Jensen [NeZero n] {p : ℝ} (hp : 1 ≤ p) (f : Tor n m → ℝ) (x : Tor n m) :
    |S f x| ^ p ≤ S (fun y => |f y| ^ p) x := by
  unfold S
  refine (jensen hp (fun j : Fin n => (f x + f (turn x j)) / 2)).trans ?_
  apply Finset.expect_le_expect
  intro j _
  simpa [Fintype.expect_eq_sum_div_card, Fin.sum_univ_two] using
    jensen hp (fun i : Fin 2 => if i = 0 then f x else f (turn x j))

theorem S_mean [NeZero n] [NeZero m] (f : Tor n m → ℝ) : (𝔼 x, S f x) = 𝔼 x, f x := by
  unfold S
  rw [Finset.expect_comm]
  refine Eq.trans ?_ (Fintype.expect_const (ι := Fin n) (𝔼 x, f x))
  apply Finset.expect_congr rfl
  intro j _
  have h : (𝔼 x, f (turn x j)) = 𝔼 x, f x :=
    Fintype.expect_equiv (Equiv.addRight ((2*m) • axis m j)) _ f (fun _ => rfl)
  rw [← Finset.expect_div, Finset.expect_add_distrib, h]
  ring

end SnowGeneral
