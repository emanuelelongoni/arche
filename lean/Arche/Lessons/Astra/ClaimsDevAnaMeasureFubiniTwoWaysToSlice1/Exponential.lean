import Mathlib
open MeasureTheory Set Real
namespace Arche.Lessons.Astra.ClaimsDevAnaMeasureFubiniTwoWaysToSlice1.Exponential

theorem certificate :
    (∫ x in Ioi (0:ℝ), (exp (-x) - exp (-3*x))/x) = log 3 := by
  let f (x t : ℝ) := exp (-t*x)
  have g (t : ℝ) (ht : t ∈ Ioc (1:ℝ) 3) : (∫ x in Ioi (0:ℝ), f x t) = t⁻¹ := by
    unfold f
    rw [integral_exp_mul_Ioi (by linarith [ht.1])]
    simp
  have i : Integrable (Function.uncurry f)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioc 1 3))) := by
    apply (integrable_prod_iff' (by unfold f Function.uncurry; fun_prop)).mpr
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact integrableOn_exp_mul_Ioi (a := -t) (by linarith [ht.1]) _
    have inv : IntegrableOn (fun t : ℝ => t⁻¹) (Ioc 1 3) :=
      (ContinuousOn.integrableOn_Icc (continuousOn_id.inv₀ (by
        intro x hx; exact ne_of_gt (lt_of_lt_of_le zero_lt_one hx.1)))).mono_set Ioc_subset_Icc_self
    apply inv.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    simp only [Function.uncurry,f,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
    exact (g t ht).symm
  calc
    _ = ∫ x in Ioi (0:ℝ), ∫ t in Ioc (1:ℝ) 3, f x t := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      change 0 < x at hx
      dsimp only
      rw [← intervalIntegral.integral_of_le (by norm_num : (1:ℝ) ≤ 3)]
      have e : f x = fun t => exp (-x*t) := by funext t; unfold f; ring_nf
      rw [e,intervalIntegral.integral_comp_mul_left exp (neg_ne_zero.mpr hx.ne'),
        integral_exp,smul_eq_mul]
      ring_nf
    _ = ∫ t in Ioc (1:ℝ) 3, ∫ x in Ioi (0:ℝ), f x t := integral_integral_swap i
    _ = ∫ t in Ioc (1:ℝ) 3, t⁻¹ := setIntegral_congr_fun measurableSet_Ioc g
    _ = _ := by
      rw [← intervalIntegral.integral_of_le (by norm_num : (1:ℝ) ≤ 3),
        integral_inv_of_pos (by norm_num) (by norm_num),div_one]

end Arche.Lessons.Astra.ClaimsDevAnaMeasureFubiniTwoWaysToSlice1.Exponential
