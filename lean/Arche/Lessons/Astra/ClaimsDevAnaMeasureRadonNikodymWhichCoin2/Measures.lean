import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevAnaMeasureRadonNikodymWhichCoin2.Measures
open Set MeasureTheory MeasureTheory.Measure
open scoped ENNReal

noncomputable abbrev L := volume.restrict (Icc (0:ℝ) 1)
noncomputable abbrev C := Measure.count.restrict (Icc (0:ℝ) 1)

theorem counting :
    L ≪ C ∧ ¬ ∃ h : ℝ → ℝ≥0∞, C.withDensity h = L := by
  constructor
  · intro s hs
    rw [C,restrict_apply' measurableSet_Icc,count_eq_zero_iff] at hs
    rw [L,restrict_apply' measurableSet_Icc,hs,measure_empty]
  · rintro ⟨h,e⟩
    have zero : h =ᵐ[C] 0 := by
      filter_upwards [ae_restrict_mem (μ := Measure.count) measurableSet_Icc] with x hx
      have eq := congrArg (fun μ : Measure ℝ => μ {x}) e
      change C.withDensity h {x} = L {x} at eq
      have he : {x} ∩ Icc (0:ℝ) 1 = {x} := inter_eq_left.mpr (singleton_subset_iff.mpr hx)
      rw [withDensity_apply _ (measurableSet_singleton _),lintegral_singleton,C,
        restrict_apply' measurableSet_Icc,he,count_singleton,mul_one,L,
        restrict_apply' measurableSet_Icc,he,measure_singleton] at eq
      exact eq
    rw [withDensity_congr_ae zero,withDensity_zero] at e
    have a := congrArg (fun μ : Measure ℝ => μ univ) e
    norm_num [L,Real.volume_Icc] at a

noncomputable abbrev H := L.restrict (Icc (0:ℝ) (1/2))

theorem both_ways :
    IsFiniteMeasure L ∧ IsFiniteMeasure H ∧
    L.withDensity ((Icc (0:ℝ) (1/2)).indicator (fun _ => (1:ℝ≥0∞))) = H ∧
    H (Ioc (1/2) 1) = 0 ∧ L (Ioc (1/2) 1) = ENNReal.ofReal (1/2) ∧
    (¬ ∃ g : ℝ → ℝ≥0∞, H.withDensity g = L) ∧
    ∀ (μ : Measure ℝ) (f : ℝ → ℝ≥0∞), Measurable f →
      (∀ᵐ x ∂μ, f x ≠ 0) → (∀ᵐ x ∂μ, f x ≠ ∞) →
      (μ.withDensity f).withDensity (fun x => (f x)⁻¹) = μ := by
  have a : H (Ioc (1/2) 1) = 0 := by
    rw [H,Measure.restrict_apply measurableSet_Ioc,show Ioc (1/2:ℝ) 1 ∩ Icc 0 (1/2) = ∅ by
      ext x; simp; grind,measure_empty]
  have b : L (Ioc (1/2) 1) = ENNReal.ofReal (1/2) := by
    rw [L,Measure.restrict_apply measurableSet_Ioc,inter_eq_left.mpr
      (show Ioc (1/2:ℝ) 1 ⊆ Icc 0 1 from fun x h => ⟨by linarith [h.1],h.2⟩),Real.volume_Ioc]
    norm_num
  refine ⟨inferInstance,inferInstance,withDensity_indicator_one measurableSet_Icc,a,b,?_,
    fun _ _ => withDensity_inv_same⟩
  rintro ⟨g,e⟩
  have z := withDensity_absolutelyContinuous H g a
  rw [e,b] at z
  norm_num at z

end Arche.Lessons.Astra.ClaimsDevAnaMeasureRadonNikodymWhichCoin2.Measures
