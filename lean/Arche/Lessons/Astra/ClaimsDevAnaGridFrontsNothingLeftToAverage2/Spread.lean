import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaGridFrontsNothingLeftToAverage2.Spread
open MeasureTheory Set Real
noncomputable section

def avg (g : ℝ → ℝ) := (1/4)*g 0 + (1/2)*g 1 + (1/4)*g 2

theorem certificate :
    let r := avg id
    r = 1 ∧ avg (fun m => (m-r)^2) = 1/2 ∧
      avg (fun m => (0-m)^2) - r^2 = 1/2 := by
  norm_num [avg]

end
end Arche.Lessons.Astra.ClaimsDevAnaGridFrontsNothingLeftToAverage2.Spread
