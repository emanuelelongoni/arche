import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaGridLaxWaveNobodyPutIn1.Factor
open MeasureTheory Set Real
noncomputable section

theorem certificate (k T : ℝ) (hk : 0 < k) (hT : 0 < T) :
    (1+k)^(T/k) < exp T := by
  rw [rpow_def_of_pos (by positivity), exp_lt_exp]
  have h := log_lt_sub_one_of_pos (show 0 < 1+k by positivity) (by linarith)
  rw [← mul_div_assoc, div_lt_iff₀ hk]
  nlinarith

end
end Arche.Lessons.Astra.ClaimsDevAnaGridLaxWaveNobodyPutIn1.Factor
