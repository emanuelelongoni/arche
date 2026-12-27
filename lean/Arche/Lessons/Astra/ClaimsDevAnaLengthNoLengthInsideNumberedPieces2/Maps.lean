import Arche.Lessons.Astra.AnaLengthAnalysis1.NotBorel
open Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevAnaLengthNoLengthInsideNumberedPieces2.Maps
open Set MeasureTheory Real Arche.Lessons.Astra.AnaLengthAnalysis1.NotBorel

theorem certificate :
    (∀ N ⊆ cantorSet, volume N = 0 ∧ volume.toOuterMeasure.IsCaratheodory N) ∧
    (∃ N ⊆ cantorSet, ¬ MeasurableSet[borel ℝ] N) ∧
    (∀ f : ℝ → ℝ, Continuous f → ∀ B : Set ℝ, MeasurableSet[borel ℝ] B →
      MeasurableSet[borel ℝ] (f ⁻¹' B)) ∧
    ContinuousOn g (Icc 0 1) ∧ StrictMonoOn g (Icc 0 1) ∧ volume (g '' cantorSet) = 1 := by
  obtain ⟨N,hN,_,h⟩ := not_borel
  refine ⟨?_,⟨N,hN,h⟩,fun _ hf _ hb => hf.measurable hb,continuous_g,strict_g,blown_up⟩
  intro S hS
  have z := measure_mono_null hS nullCantor
  exact ⟨z,volume.toOuterMeasure.isCaratheodory_of_measure_eq_zero z⟩
end Arche.Lessons.Astra.ClaimsDevAnaLengthNoLengthInsideNumberedPieces2.Maps
