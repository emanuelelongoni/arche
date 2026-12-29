import Mathlib
open Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevAnaSpreadSegmentShadowOfACircle1.Mean
open Real MeasureTheory
theorem certificate (x : ℂ) :
    let m := (2*π)⁻¹ * ∫ t in (0:ℝ)..2*π, log (1/‖x-Complex.exp (t*Complex.I)‖)
    (1 < ‖x‖ → m = -log ‖x‖) ∧ (‖x‖ < 1 → m = 0) := by
  intro m
  have e : m = -circleAverage (fun z => log ‖z-x‖) 0 1 := by
    simp only [m,one_div,log_inv, intervalIntegral.integral_neg,mul_neg,
      circleAverage,circleMap, Complex.ofReal_one, one_mul,zero_add,smul_eq_mul]
    simp_rw [norm_sub_rev x]
  constructor
  · intro h
    rw [e,circleAverage_log_norm_sub_const₂ h]
  · intro h
    rw [e,circleAverage_log_norm_sub_const_eq_posLog,neg_eq_zero,posLog_eq_zero_iff,
      abs_of_nonneg (norm_nonneg _)]
    exact h.le
end Arche.Lessons.Astra.ClaimsDevAnaSpreadSegmentShadowOfACircle1.Mean
