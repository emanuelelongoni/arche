import Arche.Lessons.Astra.ClaimsDevAnaMeasureDominatedMovingBlock3.Fixed
import Arche.Lessons.Astra.ClaimsDevAnaMeasureDominatedMovingBlock3.Moving

namespace Arche.Lessons.Astra.ClaimsDevAnaMeasureDominatedMovingBlock3.Classification
open Shared MeasureTheory Set
open scoped ENNReal

theorem certificate (a b : ℝ) :
    Limits.Claims a b ∧
    Measurable (roof (fixed a b)) ∧ Measurable (roof (moving a b)) ∧
    ((∫⁻ x, roof (fixed a b) x) < ∞ ↔ a ≤ 0 ∧ b ≤ 0 ∨ a+b < 0) ∧
    (b ≤ 1 → ((∫⁻ x, roof (moving a b) x) < ∞ ↔
      (b ≤ 0 ∧ a+b < -1) ∨ (0 < b ∧ a < -1))) := by
  refine ⟨Limits.limits a b, ?_, ?_, Fixed.finite a b, Moving.finite a b⟩
  · exact Measurable.iSup fun _ => (measurable_const.indicator measurableSet_Ioo).ennreal_ofReal
  · exact Measurable.iSup fun _ => (measurable_const.indicator measurableSet_Ico).ennreal_ofReal

end Arche.Lessons.Astra.ClaimsDevAnaMeasureDominatedMovingBlock3.Classification
