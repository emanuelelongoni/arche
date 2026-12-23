import Mathlib
open Real Filter MeasureTheory Set
open scoped Topology
namespace Arche.Lessons.Asymptotics.FalseDerivative
noncomputable def F (x : ℝ) := exp (-x) * sin (exp x)

lemma flat (n : ℕ) : Tendsto (fun x => x ^ n * F x) atTop (𝓝 0) := by
  apply squeeze_zero_norm' _ (tendsto_pow_mul_exp_neg_atTop_nhds_zero n)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  rw [F, ← mul_assoc, Real.norm_eq_abs, abs_mul, abs_of_nonneg (show 0 ≤ x^n * exp (-x) by positivity)]
  exact mul_le_of_le_one_right (by positivity) (abs_sin_le_one _)

lemma formula (x : ℝ) : deriv F x = cos (exp x) - F x := by
  have h := (((hasDerivAt_id' x).neg.exp).mul (Real.hasDerivAt_exp x).sin).deriv
  unfold F
  rw [show deriv (fun t => exp (-t) * sin (exp t)) x = _ from h]
  simp only [Pi.neg_apply, exp_neg]
  field_simp
  ring

/-- ana.asymptotics.false-derivative.witness -/
theorem witness : ContDiff ℝ (⊤) F ∧ (∀ n : ℕ, Tendsto (fun x => x^n * F x) atTop (𝓝 0)) ∧
    ¬ Tendsto (deriv F) atTop (𝓝 0) := by
  refine ⟨by unfold F; fun_prop, flat, fun h => ?_⟩
  have ht : Tendsto (fun m : ℕ => log (m * (2 * π))) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity))
  have one : Tendsto (fun m : ℕ => deriv F (log (m * (2 * π)))) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with m hm
    rw [formula, F, exp_log (by positivity)]
    have hs := sin_nat_mul_two_pi_sub 0 m
    have hc := cos_nat_mul_two_pi_sub 0 m
    simp only [sub_zero, sin_zero, neg_zero, cos_zero] at hs hc
    simp [hs, hc]
  exact zero_ne_one (tendsto_nhds_unique (h.comp ht) one)
end Arche.Lessons.Asymptotics.FalseDerivative
