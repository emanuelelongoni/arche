import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevProbFamiliesLogisticNoBestCurve2.Shared
open Real
noncomputable section

def score {ι : Type*} [Fintype ι] (v : ι → ℝ) : ℝ := ∑ i, -Real.log (1 + Real.exp (-v i))

end
end Arche.Lessons.Astra.ClaimsDevProbFamiliesLogisticNoBestCurve2.Shared
