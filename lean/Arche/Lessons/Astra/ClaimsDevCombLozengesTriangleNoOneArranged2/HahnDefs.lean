import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged2.HahnDefs

noncomputable section

/-- The finite Hahn operator in the coordinate starting at the bottom of the line. -/
def B (n m y : ℕ) : ℝ := ((n : ℝ) + m - 1 - y) * (2 * (n : ℝ) - 1 - y)
def E (n m y : ℕ) : ℝ := (y : ℝ) * ((n : ℝ) - m + y)
def eig (n k : ℕ) : ℝ := (k : ℝ) * (4 * (n : ℝ) - 1 - k)

def J (n m : ℕ) : Matrix (Fin (n + m)) (Fin (n + m)) ℝ :=
  Matrix.of fun i j =>
    if i = j then B n m i.val + E n m i.val
    else if i.val + 1 = j.val then -Real.sqrt (B n m i.val * E n m j.val)
    else if j.val + 1 = i.val then -Real.sqrt (B n m j.val * E n m i.val)
    else 0

theorem eig_lt (n m : ℕ) (hm : m ≤ n) {i j : ℕ} (h : i < j) (hj : j < n + m) :
    eig n i < eig n j := by
  have a : (0 : ℝ) < j - (i : ℝ) := sub_pos.mpr (by exact_mod_cast h)
  have b : (0 : ℝ) < 4 * (n : ℝ) - 1 - i - j := by
    have d : 1 + (i : ℝ) + j < 4 * (n : ℝ) := by
      exact_mod_cast (show 1 + i + j < 4 * n by omega)
    linarith
  unfold eig
  nlinarith [mul_pos a b]

theorem symmetric (n m : ℕ) (i j : Fin (n + m)) : J n m i j = J n m j i := by
  by_cases h : i = j
  · subst j; rfl
  simp only [J, Matrix.of_apply, h, Ne.symm h, ↓reduceIte]
  split_ifs <;> first | rfl | omega

end

end Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged2.HahnDefs
