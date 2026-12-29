import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaGridLaxWaveNobodyPutIn1.Growth
open MeasureTheory Set Real
noncomputable section

theorem certificate :
    (1.11 < √1.25 ∧ √1.25 < 1.12) ∧
    (4.9*10^9 < (1.25:ℝ)^100 ∧ (1.25:ℝ)^100 < 5*10^9) ∧
    (2.4*10^19 < (1.25:ℝ)^200 ∧ (1.25:ℝ)^200 < 2.5*10^19) := by
  constructor
  · constructor
    · rw [lt_sqrt (by norm_num)]; norm_num
    · rw [sqrt_lt (by norm_num) (by norm_num)]; norm_num
  · norm_num

end
end Arche.Lessons.Astra.ClaimsDevAnaGridLaxWaveNobodyPutIn1.Growth
