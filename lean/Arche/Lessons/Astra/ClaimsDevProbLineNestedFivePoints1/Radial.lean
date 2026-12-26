import Arche.Lessons.OperatorSemigroups.Heat
import Mathlib.MeasureTheory.Constructions.HaarToSphere

namespace Arche.Lessons.Astra.ClaimsDevProbLineNestedFivePoints1.Radial

open MeasureTheory ProbabilityTheory Set Arche.Lessons.OperatorSemigroups
open scoped ENNReal

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

private lemma polar {n : ℕ} [NeZero n] (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x : E n, f ‖x‖) = (volume : Measure (E n)).toSphere univ *
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (n - 1)) * f r := by
  let μ := (volume : Measure (E n))
  calc
    _ = ∫⁻ x : ({(0)}ᶜ : Set (E n)), f ‖x.val‖ ∂(μ.comap (↑)) := by
      rw [lintegral_subtype_comap (measurableSet_singleton _).compl fun x ↦ f ‖x‖,
        restrict_compl_singleton]
    _ = ∫⁻ x, f x.2 ∂μ.toSphere.prod (.volumeIoiPow (n - 1)) := by
      simpa [E] using μ.measurePreserving_homeomorphUnitSphereProd.lintegral_comp_emb
        (Homeomorph.measurableEmbedding _) (f ∘ Subtype.val ∘ Prod.snd)
    _ = μ.toSphere univ * ∫⁻ r : Ioi (0 : ℝ), f r ∂.volumeIoiPow (n - 1) := by
      rw [lintegral_prod _ (by fun_prop)]
      simp only [lintegral_const, mul_comm]
    _ = _ := by
      rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
      simp only [Pi.mul_apply]
      rw [lintegral_subtype_comap measurableSet_Ioi fun r => ENNReal.ofReal (r ^ (n - 1)) * f r]

theorem radial (n : ℕ) (hn : 0 < n) :
    ∃ c : ℝ≥0∞, 0 < c ∧ c < ∞ ∧ ∀ g : ℝ → ℝ≥0∞, Measurable g →
      (∫⁻ x, g ‖x‖ ∂(stdGaussian (E n))) =
        c * ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (n - 1) * Real.exp (-(r ^ 2) / 2)) * g r := by
  have : NeZero n := ⟨hn.ne'⟩
  let k := (2 * Real.pi) ^ (-(n : ℝ) / 2)
  have hk : 0 < k := by unfold k; positivity
  refine ⟨ENNReal.ofReal k * (volume : Measure (E n)).toSphere univ,
    ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hk).ne' ?_,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _), ?_⟩
  · simp only [Ne, Measure.measure_univ_eq_zero]
    exact Measure.toSphere_ne_zero _
  intro g hg
  rw [Heat.gauss_density, lintegral_withDensity_eq_lintegral_mul _ (by unfold Heat.rho; fun_prop)
    (by fun_prop)]
  simp only [Pi.mul_apply, Heat.rho, E, finrank_euclideanSpace_fin, mul_assoc]
  unfold k at hk ⊢
  simp only [ENNReal.ofReal_mul hk.le, mul_assoc]
  rw [lintegral_const_mul _ (by fun_prop), polar (n := n)
    (fun r => ENNReal.ofReal (Real.exp (-(1 / 2) * r ^ 2)) * g r) (by fun_prop)]
  congr 2
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  rw [show -(1 / 2 : ℝ) * r ^ 2 = -(r ^ 2) / 2 by ring,
    ENNReal.ofReal_mul (pow_nonneg (mem_Ioi.mp hr).le _), mul_assoc]

end Arche.Lessons.Astra.ClaimsDevProbLineNestedFivePoints1.Radial
