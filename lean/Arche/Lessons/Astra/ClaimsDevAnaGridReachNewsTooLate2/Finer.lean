import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaGridReachNewsTooLate2.Finer

noncomputable def errorBound (M r h c t : ℝ) := M/2 * (1-r) * h * (c*t)
def work (steps columns : ℕ) := steps * columns

theorem certificate (M h c t : ℝ) (steps columns : ℕ) :
    errorBound M (1/2) (h/2) c t = errorBound M (1/2) h c t / 2 ∧
    work (2*steps) (2*columns) = 4 * work steps columns ∧
    errorBound M (3/4) h c t = errorBound M (1/2) h c t / 2 := by
  unfold errorBound work
  refine ⟨?_,?_,?_⟩ <;> ring

end Arche.Lessons.Astra.ClaimsDevAnaGridReachNewsTooLate2.Finer
