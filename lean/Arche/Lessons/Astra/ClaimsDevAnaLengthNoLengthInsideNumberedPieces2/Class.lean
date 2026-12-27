import Mathlib
open Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevAnaLengthNoLengthInsideNumberedPieces2.Class
open Real
def same (x : ℝ) := ∃ q : ℚ, (q : ℝ) = x - √2

theorem certificate : same (√2 + 1/3) ∧ ¬ same (2*√2) ∧ ¬ same (3-√2) ∧ same (√2-7) := by
  refine ⟨⟨1/3,by norm_num; ring⟩,?_,?_,⟨-7,by norm_num; ring⟩⟩
  · rintro ⟨q,h⟩
    exact irrational_sqrt_two ⟨q,by linarith⟩
  · rintro ⟨q,h⟩
    exact irrational_sqrt_two ⟨(3-q)/2,by push_cast; linarith⟩
end Arche.Lessons.Astra.ClaimsDevAnaLengthNoLengthInsideNumberedPieces2.Class
