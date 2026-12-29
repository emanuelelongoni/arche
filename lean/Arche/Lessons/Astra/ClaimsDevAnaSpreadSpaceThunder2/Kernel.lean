import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaSpreadSpaceThunder2.Kernel

open Real Filter Topology

lemma limit (c d : ℝ) (hc : 0 < c) :
    Tendsto (fun t : ℝ => t / √(c^2*t^2 - d^2)) atTop (𝓝 (1/c)) := by
  have hd : Tendsto (fun t : ℝ => d / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have he : Tendsto (fun t : ℝ => √(c^2 - (d/t)^2)) atTop (𝓝 c) := by
    have h := ((tendsto_const_nhds (x := c^2)).sub (hd.pow 2)).sqrt
    rw [zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero,Real.sqrt_sq hc.le] at h
    exact h
  refine (tendsto_const_nhds.div he hc.ne').congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have h : c^2*t^2 - d^2 = t^2 * (c^2 - (d/t)^2) := by field_simp
  dsimp
  rw [h,Real.sqrt_mul (sq_nonneg t),Real.sqrt_sq ht.le,← div_div,div_self ht.ne']

lemma bound {c d t : ℝ} (hc : 0 < c) (ht : 0 < t) (hd : 0 ≤ d) (h : 2*d ≤ c*t) :
    t / √(c^2*t^2 - d^2) ≤ 2/c := by
  have hs : c*t/2 ≤ √(c^2*t^2 - d^2) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith [pow_le_pow_left₀ (by positivity : 0 ≤ 2*d) h 2, sq_nonneg (c*t)]
  rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hs) hc]
  linarith

end Arche.Lessons.Astra.ClaimsDevAnaSpreadSpaceThunder2.Kernel
