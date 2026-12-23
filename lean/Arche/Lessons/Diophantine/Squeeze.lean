import Mathlib.Tactic

namespace Arche.Lessons.Diophantine.Squeeze

/-- Step 1: four times the right side lies between two neighbouring squares. -/
lemma bounds {x y : ℤ} (h : y ^ 2 = x ^ 4 + x ^ 3 + x ^ 2 + x + 1) : -1 ≤ x ∧ x ≤ 3 := by
  have e1 : (2 * y) ^ 2 = (2 * x ^ 2 + x) ^ 2 + (3 * x ^ 2 + 4 * x + 4) := by
    linear_combination 4 * h
  have e2 : (2 * y) ^ 2 = (2 * x ^ 2 + x + 1) ^ 2 - (x - 3) * (x + 1) := by
    linear_combination 4 * h
  have pos : 0 < 3 * x ^ 2 + 4 * x + 4 := by nlinarith [sq_nonneg (3 * x + 2)]
  have nn : 0 ≤ 2 * x ^ 2 + x := by
    rcases le_or_gt 0 x with k | k
    · positivity
    · nlinarith
  have lt : 2 * x ^ 2 + x < |2 * y| := by
    refine lt_of_pow_lt_pow_left₀ 2 (abs_nonneg _) ?_
    rw [sq_abs, e1]; linarith
  have le : (2 * x ^ 2 + x + 1) ^ 2 ≤ (2 * y) ^ 2 := by
    rw [← sq_abs (2 * y)]; exact pow_le_pow_left₀ (by linarith) lt 2
  have : (x - 3) * (x + 1) ≤ 0 := by linarith
  constructor <;> by_contra k <;> nlinarith

/-- x.nt.diophantine.squeeze.solution -/
theorem squeeze (x y : ℤ) : y ^ 2 = x ^ 4 + x ^ 3 + x ^ 2 + x + 1 ↔
    (x = -1 ∧ (y = 1 ∨ y = -1)) ∨ (x = 0 ∧ (y = 1 ∨ y = -1)) ∨
      (x = 3 ∧ (y = 11 ∨ y = -11)) := by
  constructor
  · intro h
    obtain ⟨l, u⟩ := bounds h
    -- Step 2: the values are 1, 1, 5, 31, 121
    interval_cases x <;> norm_num at h ⊢
    · exact h
    · exact h
    · have : y < 3 := by nlinarith
      have : -3 < y := by nlinarith
      interval_cases y <;> omega
    · have : y < 6 := by nlinarith
      have : -6 < y := by nlinarith
      interval_cases y <;> omega
    · exact sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [h]; norm_num)
  · rintro (⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩) <;> norm_num

end Arche.Lessons.Diophantine.Squeeze
