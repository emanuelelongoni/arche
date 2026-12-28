import Mathlib
import Arche.Lessons.Astra.AnaDensityAnalysis2.Shared

namespace Arche.Lessons.Astra.ClaimsDevAnaMeasureRadonNikodymWhichCoin2.Densities

open MeasureTheory Set
open scoped ENNReal

noncomputable section

def length : Measure ℝ := volume.restrict (Icc 0 1)
def density (y : ℝ) := ENNReal.ofReal (1 / (2 * Real.sqrt y))

lemma square : length.map (fun x => x^2) = length.withDensity density := by
  unfold length
  rw [← restrict_Ioc_eq_restrict_Icc]
  ext s hs
  have hm : Measurable (fun x : ℝ => x^2) := by fun_prop
  rw [Measure.map_apply hm hs,Measure.restrict_apply (hm hs),withDensity_apply _ hs,
    Measure.restrict_restrict hs]
  have e : (fun x : ℝ => x^2) ⁻¹' s ∩ Ioc 0 1 = Real.sqrt '' (s ∩ Ioc 0 1) := by
    ext x
    constructor
    · rintro ⟨hx,hp,hu⟩
      exact ⟨x^2,⟨hx,pow_pos hp _,pow_le_one₀ hp.le hu⟩,Real.sqrt_sq hp.le⟩
    · rintro ⟨y,⟨hy,hp,hu⟩,rfl⟩
      exact ⟨show (√y)^2 ∈ s by rwa [Real.sq_sqrt hp.le],
        Real.sqrt_pos.mpr hp,Real.sqrt_le_one.mpr hu⟩
  rw [e]
  have v := lintegral_image_eq_lintegral_abs_deriv_mul
    (s := s ∩ Ioc 0 1) (f := Real.sqrt) (f' := fun y => 1 / (2 * Real.sqrt y)) (hs.inter measurableSet_Ioc)
    (fun _ h => (Real.hasDerivAt_sqrt h.2.1.ne').hasDerivWithinAt)
    (fun _ h _ k => (Real.sqrt_inj h.2.1.le k.2.1.le).mp) (fun _ => 1)
  have ha (x : ℝ) : |1 / (2 * √x)| = 1 / (2 * √x) := abs_of_nonneg (by positivity)
  simpa only [ha,mul_one,lintegral_const,Measure.restrict_apply_univ,one_mul,density] using v

def ternary (ω : ℕ → Bool) : ℝ := Real.ofDigits fun i => cond (ω i) (2 : Fin 3) 0

lemma measurable_ternary : Measurable ternary :=
  measurable_subtypeVal.comp cantorSetHomeomorphNatToBool.symm.continuous.measurable

theorem which_have_densities (P : Measure (ℕ → Bool)) [IsProbabilityMeasure P] :
    (volume.restrict (Icc (0:ℝ) (1/2)) =
      length.withDensity ((Icc 0 (1/2)).indicator 1)) ∧
    (∀ f : ℝ → ℝ≥0∞, Measure.dirac (1/2:ℝ) ≠ length.withDensity f) ∧
    (length.map (fun x => x^2) = length.withDensity density) ∧
    (∀ f : ℝ → ℝ≥0∞, P.map ternary ≠ length.withDensity f) := by
  refine ⟨?_,?_,square,?_⟩
  · rw [withDensity_indicator measurableSet_Icc,withDensity_one,length,
      Measure.restrict_restrict_of_subset (Icc_subset_Icc_right (by norm_num : (1:ℝ)/2 ≤ 1))]
  · intro f e
    have h := withDensity_absolutelyContinuous length f
    rw [← e] at h
    have hh := h (show length {(1/2:ℝ)} = 0 by simp [length])
    simp at hh
  · intro f e
    have h := withDensity_absolutelyContinuous length f
    rw [← e] at h
    have hv : length cantorSet = 0 := by
      rw [length,Measure.restrict_apply isClosed_cantorSet.measurableSet]
      exact measure_mono_null inter_subset_left Arche.Lessons.Astra.AnaDensityAnalysis2.Shared.null
    have he : ternary ⁻¹' cantorSet = univ :=
      Set.eq_univ_iff_forall.mpr ofDigits_bool_to_fin_three_mem_cantorSet
    have hh := h hv
    rw [Measure.map_apply measurable_ternary isClosed_cantorSet.measurableSet,
      he,measure_univ] at hh
    exact one_ne_zero hh

end
end Arche.Lessons.Astra.ClaimsDevAnaMeasureRadonNikodymWhichCoin2.Densities
