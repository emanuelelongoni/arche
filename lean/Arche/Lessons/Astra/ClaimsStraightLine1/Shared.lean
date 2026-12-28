import Mathlib

namespace Arche.Lessons.Astra.ClaimsStraightLine1.Shared
noncomputable section
open MeasureTheory ProbabilityTheory Set
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X Y : Ω → ℝ}

omit [IsProbabilityMeasure P] in
lemma product (h : IndepFun X Y P) {s t : Set ℝ} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    P.real (X ⁻¹' s ∩ Y ⁻¹' t) = P.real (X ⁻¹' s) * P.real (Y ⁻¹' t) := by
  simp only [Measure.real, h.measure_inter_preimage_eq_mul s t hs ht, ENNReal.toReal_mul]


end
end Arche.Lessons.Astra.ClaimsStraightLine1.Shared
