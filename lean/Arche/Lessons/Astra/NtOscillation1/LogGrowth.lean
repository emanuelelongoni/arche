import Mathlib

namespace Arche.Lessons.Astra.NtOscillation1.LogGrowth
noncomputable section
open MeasureTheory Set Filter Topology Complex


/-- Along a ray, a derivative with at most a simple pole gives at most
logarithmic growth. Multiplying the primitive by the distance kills it. -/
theorem vanish {f df : ℝ → ℂ} {L : ℂ} (hd : ∀ t, 0 < t → HasDerivAt f (df t) t)
    (hc : ∀ t, 0 < t → ContinuousAt df t)
    (hl : Tendsto (fun t : ℝ => (t:ℂ)*df t) (𝓝[>] 0) (𝓝 L)) :
    Tendsto (fun t : ℝ => (t:ℂ)*f t) (𝓝[>] 0) (𝓝 0) := by
  let C := ‖L‖ + 1
  obtain ⟨ε, he, hu⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hl.norm.eventually (gt_mem_nhds (show ‖L‖ < C by unfold C; linarith)))
  let a := ε/2
  have ha : 0 < a := half_pos he
  have bound (t : ℝ) (ht : 0 < t) (ht' : t ≤ a) :
      ‖f t‖ ≤ ‖f a‖ + C * (Real.log a - Real.log t) := by
    have hi : IntervalIntegrable df volume t a := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le ht']
      intro u h
      exact (hc u (ht.trans_le h.1)).continuousWithinAt
    have hj : IntervalIntegrable (fun u : ℝ => C * u⁻¹) volume t a := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le ht']
      intro u h
      have hn := (ht.trans_le h.1).ne'
      fun_prop (disch := assumption)
    have h1 : ‖f a - f t‖ ≤ C * (Real.log a - Real.log t) := by
      rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u h => hd u (by
        rw [uIcc_of_le ht'] at h
        exact ht.trans_le h.1)) hi]
      refine (intervalIntegral.norm_integral_le_integral_norm ht').trans
        ((intervalIntegral.integral_mono_on ht' hi.norm hj ?_).trans_eq ?_)
      · intro u h
        have h0 := ht.trans_le h.1
        have h2 : ‖(u:ℂ)*df u‖ < C := hu ⟨h0, h.2.trans_lt (half_lt_self he)⟩
        rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos h0] at h2
        rw [← div_eq_mul_inv, le_div_iff₀ h0, mul_comm]
        exact h2.le
      · rw [intervalIntegral.integral_const_mul, integral_inv_of_pos ht ha,
          Real.log_div ha.ne' ht.ne']
    exact (show ‖f t‖ ≤ ‖f a‖ + ‖f a - f t‖ by
      simpa using norm_sub_le (f a) (f a - f t)).trans (add_le_add_right h1 _)
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hx : Tendsto (fun t : ℝ => t*Real.log t) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_mul_log.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hr := (ht.mul_const (‖f a‖ + C * Real.log a)).sub (hx.const_mul C)
  rw [zero_mul, mul_zero, sub_zero] at hr
  apply squeeze_zero_norm' _ hr
  filter_upwards [Ioo_mem_nhdsGT ha] with t ht
  rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos ht.1]
  refine (mul_le_mul_of_nonneg_left (bound t ht.1 ht.2.le) ht.1.le).trans_eq ?_
  ring
end
end Arche.Lessons.Astra.NtOscillation1.LogGrowth
