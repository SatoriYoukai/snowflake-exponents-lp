import Mathlib

/-! Basic objects used in the finite obstruction and its realization in real ℓ⁴. -/
noncomputable section
open scoped BigOperators ENNReal

namespace Snow

instance factFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
abbrev X : Type := lp (fun _ : ℕ => ℝ) 4
abbrev Cube (n : ℕ) := Fin n → Bool
abbrev Tor (n m : ℕ) := Fin n → ZMod (4 * m)

def rad (b : Bool) : ℝ := if b then 1 else -1
def phi (s : ℝ) : ℝ := s * |s|

variable {n m : ℕ}

def axis (m : ℕ) (j : Fin n) : Tor n m := fun i => if i = j then 1 else 0
def step (m : ℕ) (e : Cube n) : Tor n m := fun i => if e i then 1 else 0
def eraseStep (m : ℕ) (j : Fin n) (e : Cube n) : Tor n m :=
  fun i => if i = j then 0 else step m e i

def H (F : Tor n m → ℕ → ℝ) (x : Tor n m) (a : ℕ) : ℝ :=
  𝔼 e : Cube n, F (x + step m e) a
def B (F : Tor n m → ℕ → ℝ) (x : Tor n m) (a : ℕ) (j : Fin n) : ℝ :=
  𝔼 e : Cube n, rad (e j) * F (x + step m e) a
def G (F : Tor n m → ℕ → ℝ) (j : Fin n) (x : Tor n m) (a : ℕ) : ℝ :=
  𝔼 e : Cube n, F (x + eraseStep m j e) a

end Snow
