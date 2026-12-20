import Snow.Basic

/-! The two faces of a cube in terms of its mean and first Walsh coefficient. -/
open scoped BigOperators

namespace Snow

variable {n m : ℕ}

private lemma erase_corr (F : Tor n m → ℕ → ℝ) (j : Fin n) (x : Tor n m) (a : ℕ) :
    (𝔼 e : Cube n, rad (e j) * F (x + eraseStep m j e) a) = 0 := by
  let flipBit : Cube n → Cube n := fun e i => if i = j then !(e i) else e i
  have hi : Function.Involutive flipBit := by
    intro e
    funext i
    by_cases h : i = j <;> simp [flipBit, h]
  have hc : (𝔼 e : Cube n, rad (e j) * F (x + eraseStep m j e) a) =
      𝔼 e : Cube n, -(rad (e j) * F (x + eraseStep m j e) a) := by
    refine Fintype.expect_bijective flipBit hi.bijective _ _ ?_
    intro e
    have hs : eraseStep m j (flipBit e) = eraseStep m j e := by
      funext i
      by_cases h : i = j <;> simp [eraseStep, step, flipBit, h]
    rw [hs]
    cases he : e j <;> simp [rad, flipBit, he]
  rw [Finset.expect_neg_distrib] at hc
  linarith only [hc]

theorem G_eq (F : Tor n m → ℕ → ℝ) (j : Fin n) (x : Tor n m) (a : ℕ) :
    G F j x a = H F x a - B F x a j := by
  calc
    _ = G F j x a - (𝔼 e : Cube n, rad (e j) * F (x + eraseStep m j e) a) := by
      rw [erase_corr, sub_zero]
    _ = H F x a - B F x a j := by
      unfold G H B
      rw [← Finset.expect_sub_distrib, ← Finset.expect_sub_distrib]
      apply Finset.expect_congr rfl
      intro e _
      cases he : e j with
      | false =>
        have hs : step m e = eraseStep m j e := by
          funext i
          by_cases h : i = j <;> simp [step, eraseStep, h, he]
        rw [hs]
      | true => simp [rad]

theorem G_add_eq (F : Tor n m → ℕ → ℝ) (j : Fin n) (x : Tor n m) (a : ℕ) :
    G F j (x + axis m j) a = H F x a + B F x a j := by
  calc
    _ = G F j (x + axis m j) a +
        (𝔼 e : Cube n, rad (e j) * F (x + axis m j + eraseStep m j e) a) := by
      rw [erase_corr, add_zero]
    _ = H F x a + B F x a j := by
      unfold G H B
      rw [← Finset.expect_add_distrib, ← Finset.expect_add_distrib]
      apply Finset.expect_congr rfl
      intro e _
      cases he : e j with
      | false => simp [rad]
      | true =>
        have hs : step m e = axis m j + eraseStep m j e := by
          funext i
          by_cases h : i = j <;> simp [step, axis, eraseStep, h, he]
        rw [hs, add_assoc x (axis m j)]

end Snow
