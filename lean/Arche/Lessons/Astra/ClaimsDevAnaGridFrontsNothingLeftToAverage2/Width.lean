import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaGridFrontsNothingLeftToAverage2.Width
open MeasureTheory Set Real
noncomputable section

def width (n r : ℝ) := √(n*r*(1-r))

theorem certificate : width 16 (1/2) = 2 ∧ width 64 (1/2) = 4 ∧
    ∀ n h : ℝ, 0 < n → 0 < h →
      (h * width n (1/2)) / (h/4 * width (4*n) (1/2)) = 2 := by
  have e (n : ℝ) : width n (1/2) = √n/2 := by
    unfold width
    rw [show n*(1/2)*(1-1/2) = n/4 by ring, sqrt_div' _ (by norm_num)]
    norm_num
  simp only [e]
  refine ⟨?_,?_,?_⟩
  · norm_num
  · norm_num
  · intro n h hn hh
    rw [sqrt_mul (by norm_num)]
    norm_num
    field_simp
    ring

end
end Arche.Lessons.Astra.ClaimsDevAnaGridFrontsNothingLeftToAverage2.Width
