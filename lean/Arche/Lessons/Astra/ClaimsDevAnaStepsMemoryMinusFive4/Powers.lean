import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaStepsMemoryMinusFive4.Powers

open Filter Topology

theorem growth (s : ℝ → ℝ)
    (hs : Tendsto (fun h : ℝ => (s h + 5) / h) (𝓝[≠] 0) (𝓝 3)) :
    Tendsto (fun n : ℕ => |s (1/(n:ℝ))| ^ n / (5:ℝ)^n) atTop (𝓝 (Real.exp (-3/5))) := by
  -- Fill in the removable value before differentiating.
  let t (h : ℝ) := if h = 0 then -5 else s h
  have dt : HasDerivAt t 3 0 := by
    apply hasDerivAt_iff_tendsto_slope_zero.mpr
    apply hs.congr'
    filter_upwards [self_mem_nhdsWithin] with h hh
    change h ≠ 0 at hh
    simp [t, hh, div_eq_mul_inv, mul_comm]
  let f (h : ℝ) := t h / (-5)
  have f0 : f 0 = 1 := by norm_num [f, t]
  have df : HasDerivAt f (3 / (-5)) 0 := dt.div_const _
  have dl : HasDerivAt (fun h => Real.log (f h)) (-3/5) 0 := by
    simpa [f0, div_neg_eq_neg_div, neg_div] using df.log (by simp [f0])
  have hn : Tendsto (fun n : ℕ => 1 / (n:ℝ)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_atTop_nhds_zero_nat, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact show (1 : ℝ) / n ≠ 0 by positivity
  have hp := (df.continuousAt.tendsto.comp (hn.mono_right nhdsWithin_le_nhds)).eventually
    (lt_mem_nhds (show 0 < f 0 by simp [f0]))
  apply (Real.continuous_exp.continuousAt.tendsto.comp (dl.tendsto_slope_zero.comp hn)).congr'
  filter_upwards [hp, eventually_gt_atTop 0] with n hpos hn'
  change 0 < f (1 / (n : ℝ)) at hpos
  simp only [Function.comp_apply, zero_add, f0, Real.log_one, sub_zero, smul_eq_mul,
    one_div, inv_inv, Real.exp_natCast_mul]
  rw [Real.exp_log (by simpa only [one_div] using hpos), ← abs_of_pos (by
    simpa only [one_div] using hpos : 0 < f (n : ℝ)⁻¹)]
  simp [f, t, hn'.ne', abs_div, div_pow]

end Arche.Lessons.Astra.ClaimsDevAnaStepsMemoryMinusFive4.Powers
