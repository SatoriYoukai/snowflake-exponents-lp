import SnowGeneral.Basic

/-! The functionals below are linear in the matrix of pairwise costs. -/
noncomputable section
open Snow
open scoped BigOperators
namespace SnowGeneral
variable {n m : ℕ}
abbrev Mat (n m : ℕ) := Tor n m → Tor n m → ℝ
def power (p : ℝ) (f : Tor n m → ℝ) : Mat n m := fun x y => |f x - f y| ^ p
def half [NeZero m] (d : Mat n m) : ℝ := 𝔼 x, 𝔼 j, d (turn x j) x
def micro [NeZero m] (d : Mat n m) : ℝ :=
  𝔼 x, 𝔼 j : Fin n, 𝔼 e : Cube n, d (x + eraseStep m j e) x
def walk [NeZero m] (k : ℕ) (d : Mat n m) : ℝ :=
  𝔼 x, S^[k] (fun y => d y x) x
def est [NeZero m] (a b c : ℝ) (k : ℕ) (d : Mat n m) : ℝ :=
  a * walk (k+1) d + b * walk k d + c * micro d
end SnowGeneral
