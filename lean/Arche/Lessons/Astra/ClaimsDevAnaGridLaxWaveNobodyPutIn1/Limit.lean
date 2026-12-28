import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaGridLaxWaveNobodyPutIn1.Limit
open MeasureTheory Set Real
noncomputable section

open Filter Topology

theorem certificate (r : ℝ) :
    Tendsto (fun n : ℕ => (1+r^2 * sin (2*π/n)^2)^((n:ℝ)/2)) atTop (𝓝 1) := by
  have z : Tendsto (fun n : ℕ => r^2 * (2*π)^2 / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h : Tendsto (fun n : ℕ => log (1+r^2*sin (2*π/n)^2) * ((n:ℝ)/2)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds z ?_ ?_
    · exact Eventually.of_forall fun n => mul_nonneg (log_nonneg (by simp; positivity)) (by positivity)
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have hn' : 0 < (n:ℝ) := by positivity
      have b := abs_sin_le_abs (2*π/n)
      have l := log_le_sub_one_of_pos (show 0 < 1+r^2*sin (2*π/n)^2 by positivity)
      calc
        _ ≤ r^2 * (2*π/n)^2 * ((n:ℝ)/2) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          nlinarith [mul_le_mul_of_nonneg_left (sq_le_sq.mpr b) (sq_nonneg r)]
        _ ≤ _ := by field_simp; nlinarith [sq_nonneg (r*π)]
  have e := h.rexp
  rw [exp_zero] at e
  exact e.congr (Eventually.of_forall fun _ => (rpow_def_of_pos (by positivity) _).symm)

end
end Arche.Lessons.Astra.ClaimsDevAnaGridLaxWaveNobodyPutIn1.Limit
