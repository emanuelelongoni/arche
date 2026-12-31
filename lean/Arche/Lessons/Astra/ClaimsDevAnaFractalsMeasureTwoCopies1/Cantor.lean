import Arche.Lessons.Fractals.Cantor

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal
namespace Arche.Lessons.Astra.ClaimsDevAnaFractalsMeasureTwoCopies1.Cantor

theorem certificate :
    (2 : ℝ≥0∞)⁻¹ ≤ μH[Real.log 2 / Real.log 3] cantorSet ∧
    μH[Real.log 2 / Real.log 3] cantorSet ≤ 1 :=
  ⟨Arche.Lessons.Fractals.Cantor.lower, Arche.Lessons.Fractals.Cantor.upper⟩

end Arche.Lessons.Astra.ClaimsDevAnaFractalsMeasureTwoCopies1.Cantor
