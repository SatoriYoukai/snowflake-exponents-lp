import Snow.Basic

/-! Realize a cycle of length 4m on the boundary of the square [0,m]². -/

noncomputable section
namespace Snow

variable {m : ℕ}

-- Start at (0,0) and traverse the bottom, right, top and left edges in order.
-- Truncated natural subtraction keeps the horizontal coordinate zero on the
-- last edge, and the vertical coordinate zero on the first edge.
private def edgeCoord (m t : ℕ) (b : Bool) : ℕ :=
  if b then
    if t ≤ 2 * m then t - m else if t ≤ 3 * m then m else 4 * m - t
  else
    if t ≤ m then t else if t ≤ 2 * m then m else 3 * m - t

def square (z : ZMod (4 * m)) (b : Bool) : ℝ :=
  (edgeCoord m z.val b : ℝ)

theorem square_range (z : ZMod (4 * m)) (b : Bool) :
    0 ≤ square z b ∧ square z b ≤ (m : ℝ) := by
  have h : edgeCoord m z.val b ≤ m := by
    unfold edgeCoord
    split_ifs <;> omega
  unfold square
  exact ⟨Nat.cast_nonneg _, by exact_mod_cast h⟩

private lemma edge_step {t u : ℕ} (ht : t < 4 * m)
    (hu : u = t + 1 ∨ u + 4 * m = t + 1) (b : Bool) :
    edgeCoord m u b ≤ edgeCoord m t b + 1 ∧
    edgeCoord m t b ≤ edgeCoord m u b + 1 := by
  unfold edgeCoord
  split_ifs <;> omega

-- On the horizontal edges the vertical coordinate separates the two points.
-- On the vertical edges the horizontal coordinate does so.
private lemma edge_far {t u : ℕ} (ht : t < 4 * m) (hu : u < 4 * m)
    (h : u = t + 2 * m ∨ u + 4 * m = t + 2 * m) :
    ∃ b, edgeCoord m t b + m ≤ edgeCoord m u b ∨
         edgeCoord m u b + m ≤ edgeCoord m t b := by
  by_cases hb : t ≤ m ∨ (2 * m ≤ t ∧ t ≤ 3 * m)
  · refine ⟨true, ?_⟩
    simp only [edgeCoord, if_true]
    split_ifs <;> omega
  · refine ⟨false, ?_⟩
    simp only [edgeCoord, Bool.false_eq_true, if_false]
    split_ifs <;> omega

variable [NeZero m]

private lemma cycle_add (z w : ZMod (4 * m)) :
    (z + w).val = z.val + w.val ∨ (z + w).val + 4 * m = z.val + w.val := by
  rcases lt_or_ge (z.val + w.val) (4 * m) with h | h
  · exact Or.inl (ZMod.val_add_of_lt h)
  · exact Or.inr (ZMod.val_add_val_of_le h).symm

theorem square_step (z : ZMod (4 * m)) (b : Bool) :
    |square (z + 1) b - square z b| ≤ 1 := by
  have ht := z.val_lt
  have h := cycle_add z 1
  rw [ZMod.val_one'' (by omega : 4 * m ≠ 1)] at h
  obtain ⟨h₁, h₂⟩ := edge_step ht h b
  have h₃ : square (z + 1) b ≤ square z b + 1 := by
    unfold square
    exact_mod_cast h₁
  have h₄ : square z b ≤ square (z + 1) b + 1 := by
    unfold square
    exact_mod_cast h₂
  exact abs_le.mpr ⟨by linarith only [h₄], by linarith only [h₃]⟩

theorem square_far (z : ZMod (4 * m)) :
    ∃ b, (m : ℝ) ≤ |square (z + ((2 * m : ℕ) : ZMod (4 * m))) b - square z b| := by
  have ht := z.val_lt
  have h := cycle_add z ((2 * m : ℕ) : ZMod (4 * m))
  rw [ZMod.val_natCast_of_lt (by omega : 2 * m < 4 * m)] at h
  obtain ⟨b, hb⟩ := edge_far ht (z + ((2 * m : ℕ) : ZMod (4 * m))).val_lt h
  refine ⟨b, ?_⟩
  unfold square
  rcases hb with hb | hb
  · apply le_trans _ (le_abs_self _)
    rw [le_sub_iff_add_le, add_comm]
    exact_mod_cast hb
  · rw [abs_sub_comm]
    apply le_trans _ (le_abs_self _)
    rw [le_sub_iff_add_le, add_comm]
    exact_mod_cast hb

end Snow
