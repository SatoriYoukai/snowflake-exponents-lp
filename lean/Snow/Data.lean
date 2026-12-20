import Snow.Basic

/-! A finite array with the estimates inherited from a putative embedding. -/
noncomputable section
open scoped BigOperators

namespace Snow
variable {n m : ℕ}

/-- Step scale is measured in fourth powers. -/
structure Bounds (F : Tor n m → ℕ → ℝ) (s : Finset ℕ) (A : ℝ) : Prop where
  size (x : Tor n m) : (∑ a ∈ s, (F x a)^4) ≤ (m:ℝ)^2 * A
  small (x : Tor n m) (e : Cube n) :
    (∑ a ∈ s, (F (x + step m e) a - F x a)^4) ≤ A
  far (x : Tor n m) (j : Fin n) :
    (m:ℝ)^2 ≤ 2 * ∑ a ∈ s, (F (x + (2*m) • axis m j) a - F x a)^4

def cost (F : Tor n m → ℕ → ℝ) (s : Finset ℕ) (j : Fin n) (x : Tor n m)
    (k : ℕ) : ℝ :=
  ∑ a ∈ s, (phi (G F j (x + k • axis m j) a) - phi (G F j x a))^2

def Good (D : ℝ) (f : X → X) : Prop :=
  ∀ x y : X, ‖x-y‖^2 ≤ ‖f x-f y‖^4 ∧ ‖f x-f y‖^4 ≤ D^4 * ‖x-y‖^2

end Snow
