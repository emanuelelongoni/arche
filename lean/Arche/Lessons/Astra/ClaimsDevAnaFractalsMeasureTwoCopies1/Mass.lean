import Arche.Lessons.Fractals.Mass
open Set MeasureTheory MeasureTheory.Measure Metric
open scoped ENNReal NNReal
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaFractalsMeasureTwoCopies1.Mass

theorem certificate (μ : Measure ℝ) (E : Set ℝ) (hE : MeasurableSet E) (h : μ E = 1)
    (growth : ∀ U : Set ℝ, IsClosed U → ediam U ≤ 1 → μ U ≤ 5 * ediam U ^ (1/2:ℝ)) :
    1/5 ≤ μH[(1/2:ℝ)] E ∧ 1/2 ≤ dimH E := by
  have a := Arche.Lessons.Fractals.Mass.mass μ hE (by simp [h]) (by simp [h])
    (1/2) 5 (by norm_num) 1 (by norm_num) (by norm_num; exact growth)
  exact ⟨by simpa [h] using a.1,by simpa using a.2.2⟩
end Arche.Lessons.Astra.ClaimsDevAnaFractalsMeasureTwoCopies1.Mass
