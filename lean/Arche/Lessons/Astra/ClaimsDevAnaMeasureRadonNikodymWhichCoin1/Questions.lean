import Mathlib
open Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevAnaMeasureRadonNikodymWhichCoin1.Questions

open _root_.MeasureTheory

/-- Applies in particular to length on the Borel unit interval. -/
theorem certificate {X : Type*} [m : MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (h : X → ℝ) (hi : Integrable h μ) (hp : ∀ x, 0 ≤ h x)
    (G : MeasurableSpace X) (hg : G ≤ m) :
    ∃ k : X → ℝ, Measurable[G] k ∧ Integrable k μ ∧ (∀ x, 0 ≤ k x) ∧
      ∀ A : Set X, MeasurableSet[G] A → (∫ x in A, k x ∂μ) = ∫ x in A, h x ∂μ := by
  let k := fun x => max (μ[h | G] x) 0
  have eq : μ[h | G] =ᵐ[μ] k := by
    filter_upwards [condExp_nonneg (m := G) (show 0 ≤ᵐ[μ] h from Eventually.of_forall hp)] with x hx
    exact (max_eq_left hx).symm
  refine ⟨k,stronglyMeasurable_condExp.measurable.max measurable_const,
    integrable_condExp.congr eq,fun x => le_max_right _ _,fun A hA => ?_⟩
  exact (integral_congr_ae (ae_restrict_of_ae eq.symm)).trans (setIntegral_condExp hg hi hA)
end Arche.Lessons.Astra.ClaimsDevAnaMeasureRadonNikodymWhichCoin1.Questions
