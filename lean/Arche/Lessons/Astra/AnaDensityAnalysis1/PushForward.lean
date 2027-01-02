import Mathlib

open MeasureTheory Set
open scoped ENNReal Function

namespace Arche.Lessons.Astra.AnaDensityAnalysis1.PushForward
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) {φ : X → Y}

theorem image_measure (hφ : Measurable φ) :
    (∀ B, MeasurableSet B → μ.map φ B = μ (φ ⁻¹' B)) ∧
    (∀ B : ℕ → Set Y, (∀ i, MeasurableSet (B i)) → Pairwise (Disjoint on B) →
      μ (φ ⁻¹' ⋃ i, B i) = ∑' i, μ (φ ⁻¹' B i)) ∧
    (∀ g : Y → ℝ≥0∞, Measurable g → ∫⁻ y, g y ∂μ.map φ = ∫⁻ x, g (φ x) ∂μ) ∧
    (∀ g : Y → ℂ, Measurable g →
      (Integrable g (μ.map φ) ↔ Integrable (g ∘ φ) μ) ∧
      (Integrable g (μ.map φ) → ∫ y, g y ∂μ.map φ = ∫ x, g (φ x) ∂μ)) := by
  refine ⟨fun _ hB => Measure.map_apply hφ hB, ?_, ?_⟩
  · intro B hB hd
    rw [preimage_iUnion, measure_iUnion (fun i j hij => (hd hij).preimage φ)
      (fun i => hφ (hB i))]
  have pos : ∀ g : Y → ℝ≥0∞, Measurable g →
      ∫⁻ y, g y ∂μ.map φ = ∫⁻ x, g (φ x) ∂μ := by
    intro g hg
    refine Measurable.ennreal_induction
      (motive := fun f => ∫⁻ y, f y ∂μ.map φ = ∫⁻ x, f (φ x) ∂μ) ?_ ?_ ?_ hg
    · intro c s hs
      have e : (fun x => s.indicator (fun _ => c) (φ x)) =
          (φ ⁻¹' s).indicator (fun _ => c) := by
        ext x
        by_cases hx : φ x ∈ s <;> simp [hx]
      rw [e, lintegral_indicator hs, lintegral_indicator (hφ hs), setLIntegral_const,
        setLIntegral_const, Measure.map_apply hφ hs]
    · intro f g _ hf _ ih jh
      simp only [Pi.add_apply, lintegral_add_left hf,
        lintegral_add_left (show Measurable (fun x => f (φ x)) from hf.comp hφ), ih, jh]
    · intro f hf hm ih
      rw [lintegral_iSup hf hm, lintegral_iSup
        (f := fun n x => f n (φ x)) (fun n => (hf n).comp hφ)
        (fun _ _ hij x => hm hij (φ x))]
      exact iSup_congr ih
  refine ⟨pos, ?_⟩
  intro g hg
  have eqv : Integrable g (μ.map φ) ↔ Integrable (g ∘ φ) μ := by
    have e := pos _ hg.eNorm
    simp only [Integrable, hg.aestronglyMeasurable, (hg.comp hφ).aestronglyMeasurable,
      true_and, HasFiniteIntegral, Function.comp_apply, e]
  refine ⟨eqv, fun hi => ?_⟩
  have hcomp := eqv.mp hi
  have realPart (f : Y → ℝ) (hf : Measurable f) (h : Integrable f (μ.map φ))
      (h' : Integrable (fun x => f (φ x)) μ) :
      ∫ y, f y ∂μ.map φ = ∫ x, f (φ x) ∂μ := by
    rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part h,
      integral_eq_lintegral_pos_part_sub_lintegral_neg_part h',
      pos _ hf.ennreal_ofReal, pos (fun y => ENNReal.ofReal (-f y)) hf.neg.ennreal_ofReal]
  exact Complex.ext ((integral_re hi).symm.trans
    ((realPart _ hg.re hi.re hcomp.re).trans (integral_re hcomp)))
    ((integral_im hi).symm.trans ((realPart _ hg.im hi.im hcomp.im).trans (integral_im hcomp)))

end Arche.Lessons.Astra.AnaDensityAnalysis1.PushForward
