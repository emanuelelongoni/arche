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

end Arche.Lessons.Astra.ClaimsDevAnaMeasureRadonNikodymWhichCoin2.Measures
