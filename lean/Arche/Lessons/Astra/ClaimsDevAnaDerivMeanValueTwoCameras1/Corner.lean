import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaDerivMeanValueTwoCameras1.Corner

/-- On one side of zero the proposed linear term can only increase the error. -/
theorem certificate (c h : ℝ) (hh : 0 < h) :
    1 ≤ abs (|h| - c * h) / h ∨ 1 ≤ abs (|-h| + c * h) / h := by
  rw [le_div_iff₀ hh, le_div_iff₀ hh, one_mul, abs_neg, abs_of_pos hh]
  rcases le_total (c * h) 0 with hc | hc
  · exact Or.inl ((show h ≤ h - c * h by linarith).trans (le_abs_self _))
  · exact Or.inr ((le_add_of_nonneg_right hc).trans (le_abs_self _))

end Arche.Lessons.Astra.ClaimsDevAnaDerivMeanValueTwoCameras1.Corner
