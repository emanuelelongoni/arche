import Arche.Lessons.Astra.ClaimsDevAnaNearNestedNowhereToMeet1.Shared

namespace Arche.Lessons.Astra.ClaimsDevAnaNearNestedNowhereToMeet1.Area
open Arche.Lessons.Astra.ClaimsDevAnaNearNestedNowhereToMeet1.Shared MeasureTheory Filter Topology

theorem area_limit (s t : ℝ) :
    Tendsto (fun n => ∫ x in spanI, |ramp s t x - evening n x|) atTop
      (𝓝 (∫ x in spanI, |ramp s t x - step x|)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
  · intro n
    exact ((cont s t).sub (cont 0 (width n))).abs.aestronglyMeasurable
  · unfold spanI
    exact integrable_const _
  · intro n
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_abs, abs_le]
    have ha := bounds s t x
    have hb := bounds 0 (width n) x
    unfold evening
    constructor <;> linarith
  · filter_upwards with x
    apply tendsto_const_nhds.congr'
    by_cases h : x ≤ 0
    · filter_upwards with n
      simp only [left n h, step, h, ↓reduceIte]
    · filter_upwards [tend.eventually (gt_mem_nhds (lt_of_not_ge h))] with n hn
      simp only [right n (le_of_lt hn), step, h, ↓reduceIte]

end Arche.Lessons.Astra.ClaimsDevAnaNearNestedNowhereToMeet1.Area
