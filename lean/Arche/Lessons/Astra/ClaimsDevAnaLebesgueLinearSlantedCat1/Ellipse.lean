import Mathlib

open MeasureTheory Metric Real Set
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaLebesgueLinearSlantedCat1.Ellipse

private def disc := {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 ≤ 1}

/-- The Euclidean unit disc in product coordinates. -/
private lemma area_disc : volume disc = ENNReal.ofReal π := by
  have e : closedBall (0 : ℂ) 1 = Complex.measurableEquivRealProd ⁻¹' disc := by
    ext z
    rw [mem_closedBall_zero_iff, ← sq_le_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm,
      Complex.normSq_apply]
    simp [disc, Complex.measurableEquivRealProd_apply, sq]
  rw [← Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv, ← e,
    Complex.volume_closedBall, ENNReal.ofReal_one, one_pow, one_mul,
    ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi]

/-- Stretch the two coordinates of the disc by a and b. -/
theorem certificate {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    volume {z : ℝ × ℝ | (z.1 / a)^2 + (z.2 / b)^2 ≤ 1} = ENNReal.ofReal (π * a * b) := by
  let f : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ := LinearMap.prodMap (a • LinearMap.id) (b • LinearMap.id)
  have det : LinearMap.det f = a * b := by
    rw [LinearMap.det_prodMap]
    simp
  have image : {z : ℝ × ℝ | (z.1 / a)^2 + (z.2 / b)^2 ≤ 1} = f '' disc := by
    ext z
    constructor
    · intro hz
      refine ⟨(z.1 / a, z.2 / b), hz, ?_⟩
      change (a * (z.1 / a), b * (z.2 / b)) = z
      simp [mul_div_cancel₀, ha.ne', hb.ne']
    · rintro ⟨w, hw, rfl⟩
      change (a * w.1 / a)^2 + (b * w.2 / b)^2 ≤ 1
      rwa [mul_div_cancel_left₀ _ ha.ne', mul_div_cancel_left₀ _ hb.ne']
  rw [image, Measure.addHaar_image_linearMap, det, abs_of_pos (mul_pos ha hb), area_disc,
    ← ENNReal.ofReal_mul (mul_pos ha hb).le]
  congr 1
  ring

end Arche.Lessons.Astra.ClaimsDevAnaLebesgueLinearSlantedCat1.Ellipse
