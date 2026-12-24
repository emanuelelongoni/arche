import Mathlib

namespace Arche.Lessons.AnalyticPrimes.LogRatio
open Real Filter Topology
noncomputable section

/-- A constant factor does not change the size of the logarithm: `ln x / ln (d x) → 1`. -/
theorem logRatio {d : ℝ} (hd : 0 < d) :
    Tendsto (fun x : ℝ => log x / log (d*x)) atTop (𝓝 1) := by
  have l : Tendsto (fun x : ℝ => (log d / log x + 1)⁻¹) atTop (𝓝 (0+1)⁻¹) :=
    ((tendsto_log_atTop.const_div_atTop _).add_const 1).inv₀ (by norm_num)
  rw [zero_add, inv_one] at l
  refine l.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with x hx
  have := log_pos hx
  rw [log_mul hd.ne' (by linarith)]
  field_simp

end
end Arche.Lessons.AnalyticPrimes.LogRatio
