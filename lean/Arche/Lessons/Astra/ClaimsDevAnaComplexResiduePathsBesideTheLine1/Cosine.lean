import Arche.Lessons.Astra.ClaimsDevAnaTransformInversionFourTimesBack1.Corner

open Real MeasureTheory
namespace Arche.Lessons.Astra.ClaimsDevAnaComplexResiduePathsBesideTheLine1.Cosine

theorem certificate :
    (∀ t : ℝ, 0 ≤ t → (∫ x : ℝ, cos (t*x)/(1+x^2)) = π * exp (-t)) ∧
    Complex.cos Complex.I = (↑((exp 1 + 1 / exp 1)/2 : ℝ) : ℂ) ∧
    π < π * (Complex.cos Complex.I).re := by
  have he : Complex.cos Complex.I = (↑(cosh 1) : ℂ) := by
    rw [Complex.ofReal_cosh, ← Complex.cos_mul_I]
    simp
  refine ⟨fun t ht => ?_, ?_, ?_⟩
  · have h := Arche.Lessons.Astra.ClaimsDevAnaTransformInversionFourTimesBack1.Corner.certificate.2.1
      (t / (2*π))
    rw [abs_of_nonneg (by positivity : 0 ≤ t/(2*π)),
      show -2*π*(t/(2*π)) = -t by field_simp] at h
    rw [← h]
    apply integral_congr_ae
    filter_upwards with x
    rw [show 2*π*x*(t/(2*π)) = t*x by field_simp]
  · rw [he, Real.cosh_eq, exp_neg, one_div]
  · rw [he, Complex.ofReal_re]
    exact lt_mul_of_one_lt_right pi_pos (Real.one_lt_cosh.mpr one_ne_zero)

end Arche.Lessons.Astra.ClaimsDevAnaComplexResiduePathsBesideTheLine1.Cosine
