import Arche.Lessons.Astra.ClaimsDevAnaNearNestedNowhereToMeet1.Gap
import Arche.Lessons.Astra.ClaimsDevAnaNearNestedNowhereToMeet1.Area
import Arche.Lessons.Astra.ClaimsDevAnaNearNestedNowhereToMeet1.Positive

namespace Arche.Lessons.Astra.ClaimsDevAnaNearNestedNowhereToMeet1.Evening
open Arche.Lessons.Astra.ClaimsDevAnaNearNestedNowhereToMeet1.Shared MeasureTheory Filter Topology Set

theorem certificate :
    (∀ s t : ℝ, s ∈ spanI → t ∈ spanI → s < t →
      Tendsto (fun n => ∫ x in spanI, |ramp s t x - evening n x|) atTop
        (𝓝 (∫ x in spanI, |ramp s t x - step x|)) ∧
      0 < ∫ x in spanI, |ramp s t x - step x|) ∧
    (∀ f : ℝ → ℝ, ContinuousOn f spanI → MonotoneOn f spanI → MapsTo f spanI (Icc 0 1) →
      (∀ n, IsGreatest ((fun x => |f x - evening n x|) '' spanI) (Gap.gap f n)) ∧
      Tendsto (Gap.gap f) atTop (𝓝 (max (f 0) (1 - f 0))) ∧
      1/2 ≤ max (f 0) (1 - f 0)) :=
  ⟨fun s t hs ht hst => ⟨Area.area_limit s t, Positive.area_pos s t hs ht hst⟩, Gap.largest⟩
end Arche.Lessons.Astra.ClaimsDevAnaNearNestedNowhereToMeet1.Evening
