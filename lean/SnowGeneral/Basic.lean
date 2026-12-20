import Snow.Basic

/-! Scalar finite averages and the sequence and function spaces of the general theorem. -/
noncomputable section
open Snow MeasureTheory
open scoped ENNReal BigOperators
namespace SnowGeneral

abbrev Source (q : ℝ) := lp (fun _ : ℕ => ℝ) (ENNReal.ofReal q)
abbrev Target (p : ℝ) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) :=
  Lp ℝ (ENNReal.ofReal p) μ

variable {n m : ℕ}

def turn (x : Tor n m) (j : Fin n) := x + (2*m) • axis m j

def S (f : Tor n m → ℝ) (x : Tor n m) : ℝ :=
  𝔼 j : Fin n, ((f x + f (turn x j)) / 2)

def gam (p : ℝ) (f : Tor n m → ℝ) (x : Tor n m) : ℝ :=
  𝔼 j : Fin n, |f (turn x j) - f x| ^ p

def face (f : Tor n m → ℝ) (j : Fin n) (x : Tor n m) : ℝ :=
  𝔼 e : Cube n, f (x + eraseStep m j e)

end SnowGeneral
