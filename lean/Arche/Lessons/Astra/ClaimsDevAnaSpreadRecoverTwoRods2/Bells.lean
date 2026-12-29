import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaSpreadRecoverTwoRods2.Bells
open Real MeasureTheory Filter Topology Set
noncomputable section

def kernel (t z : ℝ) := 1 / √(4 * π * t) * exp (-(1 / (4 * t)) * z^2)

def heat (f : ℝ → ℝ) (x t : ℝ) := ∫ y, kernel t (x-y) * f y

theorem two_corners {t : ℝ} (ht : 0 < t) (x : ℝ) :
    0 < heat ((Icc (0:ℝ) 1).indicator (fun _ => 1)) x t := by
  have eq : (fun y => kernel t (x-y) * (Icc (0:ℝ) 1).indicator (fun _ => (1:ℝ)) y) =
      (Icc (0:ℝ) 1).indicator (fun y => kernel t (x-y)) := by
    ext y
    by_cases h : y ∈ Icc (0:ℝ) 1 <;> simp [h]
  unfold heat
  rw [eq, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  apply intervalIntegral.intervalIntegral_pos_of_pos _ _ zero_lt_one
  · exact Continuous.intervalIntegrable (by unfold kernel; fun_prop) _ _
  · intro y
    unfold kernel
    positivity

private theorem mass_limit {f : ℝ → ℝ} (hf : Integrable f) :
    Tendsto (fun t => √t * heat f 0 t) atTop (𝓝 (1 / √(4*π) * ∫ y, f y)) := by
  let g := fun t y : ℝ => exp (-(1/(4*t)) * (0-y)^2) * f y
  have h : Tendsto (fun t => ∫ y, g t y) atTop (𝓝 (∫ y, f y)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun y => ‖f y‖) _ _ hf.norm
    · exact ae_of_all _ fun y => by
        have h0 : Tendsto (fun t : ℝ => 1/(4*t)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 4))
        simpa only [Function.comp_def, g, neg_zero, zero_mul, Real.exp_zero, one_mul] using
          ((Real.continuous_exp.continuousAt.tendsto.comp (h0.neg.mul_const ((0-y)^2))).mul_const (f y))
    · exact Eventually.of_forall fun t =>
        (show Continuous (fun y : ℝ => exp (-(1/(4*t)) * (0-y)^2)) by fun_prop).aestronglyMeasurable.mul
          hf.aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
      refine ae_of_all _ fun y => ?_
      unfold g
      rw [norm_mul, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by simp; positivity) (sq_nonneg _)))
  apply (h.const_mul (1/√(4*π))).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  unfold heat kernel g
  rw [← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun y => ?_
  rw [sqrt_mul (by positivity : (0:ℝ) ≤ 4 * π)]
  field_simp

def bell (x : ℝ) := exp (-(x^2))

private lemma slope (x : ℝ) : HasDerivAt bell (-2*x*bell x) x := by
  apply (((hasDerivAt_id' x).pow 2).neg.exp).congr_deriv
  simp [bell]
  ring

theorem long_after :
    ¬ Tendsto (fun t => √t * heat bell 0 t) atTop (𝓝 0) ∧
    Tendsto (fun t => √t * heat (fun x => x * bell x) 0 t) atTop (𝓝 0) ∧
    ¬ Tendsto (fun t => √t * heat (fun x => (1 - x^2) * bell x) 0 t) atTop (𝓝 0) ∧
    Tendsto (fun t => √t * heat (fun x => (1 - 2*x^2) * bell x) 0 t) atTop (𝓝 0) := by
  have a : Integrable bell := by simpa [bell] using! integrable_exp_neg_mul_sq zero_lt_one
  have b : Integrable (fun x => x * bell x) := by
    simpa [bell] using integrable_mul_exp_neg_mul_sq zero_lt_one
  have c : Integrable (fun x => x^2 * bell x) := by
    simpa [bell, Real.rpow_two] using integrable_rpow_mul_exp_neg_mul_sq zero_lt_one
      (by norm_num : (-1:ℝ) < 2)
  have d : Integrable (fun x => (1 - x^2) * bell x) := by
    simpa only [sub_mul, one_mul] using! a.sub c
  have e : Integrable (fun x => (1 - 2*x^2) * bell x) := by
    simpa only [sub_mul, one_mul, mul_assoc] using! a.sub (c.const_mul 2)
  have ia : (∫ x, bell x) = √π := by simpa [bell] using integral_gaussian 1
  have ib : (∫ x, x * bell x) = 0 := by
    refine integral_eq_zero_of_hasDerivAt_of_integrable (fun x => ?_) b (a.const_mul (-1/2))
    exact ((slope x).const_mul (-1/2)).congr_deriv (by ring)
  have ie : (∫ x, (1 - 2*x^2) * bell x) = 0 := by
    refine integral_eq_zero_of_hasDerivAt_of_integrable (fun x => ?_) e b
    exact ((hasDerivAt_id' x).mul (slope x)).congr_deriv (by ring)
  have id' : (∫ x, (1 - x^2) * bell x) = √π/2 := by
    have h := ie
    simp_rw [sub_mul, one_mul, mul_assoc] at h ⊢
    rw [integral_sub a (c.const_mul 2), integral_const_mul, ia] at h
    rw [integral_sub a c, ia]
    linarith
  refine ⟨fun h => ?_, ?_, fun h => ?_, ?_⟩
  · have r := tendsto_nhds_unique (mass_limit a) h
    rw [ia] at r
    exact (by positivity : 0 < 1 / √(4*π) * √π).ne' r
  · simpa [ib] using mass_limit b
  · have r := tendsto_nhds_unique (mass_limit d) h
    rw [id'] at r
    exact (by positivity : 0 < 1 / √(4*π) * (√π/2)).ne' r
  · simpa [ie] using mass_limit e

end
end Arche.Lessons.Astra.ClaimsDevAnaSpreadRecoverTwoRods2.Bells
