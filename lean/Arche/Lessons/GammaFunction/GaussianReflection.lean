import Mathlib
open Real Set Filter MeasureTheory Topology
namespace Arche.Lessons.GammaFunction.GaussianReflection

lemma half : Gamma (1/2) = √π := by
  have h := Gamma_mul_Gamma_one_sub (1/2)
  rw [show (1:ℝ)-1/2 = 1/2 by norm_num, mul_one_div, sin_pi_div_two, div_one,
    ← sq] at h
  exact (sqrt_sq (Gamma_pos_of_pos one_half_pos).le).symm.trans (congrArg sqrt h)

lemma substitute :
    Gamma (1/2) = 2 * ∫ x in Ioi (0:ℝ), exp (-x^2) := by
  rw [Gamma_eq_integral one_half_pos, ← integral_comp_rpow_Ioi_of_pos zero_lt_two,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have h : 0 < x := hx
  have e : (x ^ (2:ℝ)) ^ (1 / (2:ℝ) - 1) = x⁻¹ := by
    rw [← rpow_mul h.le, show (2:ℝ)*(1/2-1) = -1 by norm_num, rpow_neg h.le, rpow_one]
  rw [smul_eq_mul, e]
  norm_num
  field_simp

/-- ana.integral.gaussian.proof-by-the-reflection-formula -/
theorem gaussian :
    (∫ x : ℝ, exp (-x^2)) = √π ∧
    Tendsto (fun R : ℝ => ∫ x in -R..R, exp (-x^2)) atTop (𝓝 (√π)) := by
  let f := fun x : ℝ => exp (-x^2)
  have hi : Integrable f := by simpa [f] using integrable_exp_neg_mul_sq zero_lt_one
  have mirror : (∫ x in Iic (0:ℝ), f x) = ∫ x in Ioi (0:ℝ), f x := by
    simpa [f] using (integral_comp_neg_Ioi 0 f).symm
  have all : (∫ x, f x) = √π := by
    rw [← integral_add_compl (s := Ioi 0) measurableSet_Ioi hi, compl_Ioi,
      mirror, ← two_mul, ← half, substitute]
  refine ⟨all, ?_⟩
  rw [← all]
  exact intervalIntegral_tendsto_integral hi tendsto_neg_atTop_atBot tendsto_id
end Arche.Lessons.GammaFunction.GaussianReflection
