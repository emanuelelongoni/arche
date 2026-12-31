import Mathlib
open MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaMeasureFubiniTwoWaysToSlice1.Slices

def slice (E : Set (ℝ × ℝ)) (y : ℝ) := (fun x => (x,y)) ⁻¹' E

theorem cat {E F : Set (ℝ × ℝ)} (he : NullMeasurableSet E volume)
    (hf : NullMeasurableSet F volume)
    (h : ∀ y, ∃ t, slice F y = (fun x => x+t) '' slice E y) :
    volume E = volume F := by
  have area (S : Set (ℝ × ℝ)) (hs : NullMeasurableSet S volume) :
      volume S = ∫⁻ y, volume (slice S y) := by
    have p : MeasurePreserving Prod.swap (volume : Measure (ℝ × ℝ)) volume :=
      measurePreserving_swap
    rw [← p.measure_preimage_equiv (f := MeasurableEquiv.prodComm) S]
    exact Measure.prod_apply₀ (hs.preimage p.quasiMeasurePreserving)
  rw [area E he, area F hf]
  apply lintegral_congr
  intro y
  obtain ⟨t,ht⟩ := h y
  rw [ht,image_add_right,measure_preimage_add_right]

theorem layers {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    {f : X → ℝ≥0∞} (hf : Measurable f) :
    let S := {p : X × ℝ | 0 ≤ p.2 ∧ ENNReal.ofReal p.2 < f p.1}
    μ.prod volume S = (∫⁻ x, f x ∂μ) ∧
    μ.prod volume S = ∫⁻ t in Ioi (0:ℝ), μ {x | ENNReal.ofReal t < f x} := by
  intro S
  have m : MeasurableSet S := (measurableSet_le measurable_const measurable_snd).inter
    (measurableSet_lt measurable_snd.ennreal_ofReal (hf.comp measurable_fst))
  constructor
  · rw [Measure.prod_apply m]
    apply lintegral_congr
    intro x
    by_cases h : f x = ∞
    · have e : Prod.mk x ⁻¹' S = Ici (0:ℝ) := by
        ext t; simp [S,h,ENNReal.ofReal_lt_top]
      rw [e,Real.volume_Ici,h]
    have e : Prod.mk x ⁻¹' S = Ico (0:ℝ) (f x).toReal := by
      ext t
      change (0 ≤ t ∧ ENNReal.ofReal t < f x) ↔ 0 ≤ t ∧ t < (f x).toReal
      exact and_congr_right fun ht => by
        rw [← ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top h,ENNReal.toReal_ofReal ht]
    rw [e,Real.volume_Ico,sub_zero,ENNReal.ofReal_toReal h]
  · rw [Measure.prod_apply_symm m,restrict_Ioi_eq_restrict_Ici,
      ← lintegral_indicator measurableSet_Ici]
    apply lintegral_congr
    intro t
    by_cases ht : 0 ≤ t
    · rw [indicator_of_mem ht]
      simp [S,ht]
    · rw [indicator_of_notMem (show t ∉ Ici 0 from ht)]
      simp [S,ht]

theorem overlap {A B : Set ℝ} (a : MeasurableSet A) (b : MeasurableSet B) :
    (∫⁻ t : ℝ, volume (A ∩ ((fun y => y+t) '' B))) = volume A * volume B := by
  let S := {p : ℝ × ℝ | p.1 ∈ A ∧ p.1-p.2 ∈ B}
  have m : MeasurableSet S := (measurable_fst a).inter ((measurable_fst.sub measurable_snd) b)
  calc
    _ = (volume.prod volume) S := by
      rw [Measure.prod_apply_symm m]
      apply lintegral_congr
      intro t
      congr 1
      ext x
      change (x ∈ A ∧ x ∈ (fun y => y+t) '' B) ↔ (x ∈ A ∧ x-t ∈ B)
      rw [image_add_right,mem_preimage,sub_eq_add_neg]
    _ = _ := by
      rw [Measure.prod_apply m]
      have e (x : ℝ) : volume (Prod.mk x ⁻¹' S) = A.indicator (fun _ => volume B) x := by
        by_cases h : x ∈ A
        · rw [indicator_of_mem h]
          have eq : Prod.mk x ⁻¹' S = (fun t : ℝ => t + -x) ⁻¹' ((fun y => -y) ⁻¹' B) := by
            ext t
            simp [S,h,sub_eq_add_neg]
          rw [eq,measure_preimage_add_right,measure_preimage_neg]
        · simp [S,h]
      simp_rw [e]
      rw [lintegral_indicator a,setLIntegral_const,mul_comm]

end Arche.Lessons.Astra.ClaimsDevAnaMeasureFubiniTwoWaysToSlice1.Slices
