import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaDerivMeanValueTwoCameras1.Slope
open Filter Topology

theorem certificate {f : ℝ → ℝ} {s x : ℝ} (hf : HasDerivAt f s x) (c : ℝ) :
    Tendsto (fun h => |f (x+h) - f x - c*h| / |h|) (𝓝[≠] 0) (𝓝 |c-s|) := by
  rw [abs_sub_comm c]
  apply (hf.tendsto_slope_zero.sub (tendsto_const_nhds (x := c))).abs.congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hn : h ≠ 0 := hh
  rw [← abs_div, smul_eq_mul, ← div_eq_inv_mul, sub_div _ (c*h), mul_div_cancel_right₀ _ hn]

end Arche.Lessons.Astra.ClaimsDevAnaDerivMeanValueTwoCameras1.Slope
