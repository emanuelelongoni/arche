import Mathlib
namespace Arche.Lessons.Astra.ClaimsDeterminant1.Volume
open MeasureTheory

theorem same_factor {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (A : E →ₗ[ℝ] E) (S : Set E) :
    μ (A '' S) = ENNReal.ofReal |LinearMap.det A| * μ S :=
  μ.addHaar_image_linearMap A S

end Arche.Lessons.Astra.ClaimsDeterminant1.Volume
