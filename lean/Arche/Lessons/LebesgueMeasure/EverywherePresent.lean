import Mathlib
import Arche.Lessons.LebesgueMeasure.Differentiation

open MeasureTheory Set Metric Filter Topology
namespace Arche.Lessons.LebesgueMeasure.EverywherePresent

/-- x.ana.lebesgue.everywhere-present.solution. A bounded interval is
a bounded order-connected subset of the line. -/
theorem conull {E : Set ℝ} (hE : MeasurableSet E) {c : ℝ} (hc : 0 < c)
    (h : ∀ I : Set ℝ, Bornology.IsBounded I → OrdConnected I →
      c * volume.real I ≤ volume.real (E ∩ I)) :
    volume Eᶜ = 0 := by
  change ∀ᵐ x ∂volume, x ∈ E
  filter_upwards [Differentiation.density volume hE] with x hx
  by_contra hxE
  rw [indicator_of_notMem hxE] at hx
  have low : c ≤ 0 := by
    apply ge_of_tendsto hx
    filter_upwards [self_mem_nhdsWithin] with r hr
    change 0 < r at hr
    have hp : 0 < volume.real (ball x r) := by
      rw [Real.volume_real_ball hr.le]
      positivity
    rw [le_div_iff₀ hp]
    exact h _ isBounded_ball (by rw [Real.ball_eq_Ioo]; infer_instance)
  exact hc.not_ge low

end Arche.Lessons.LebesgueMeasure.EverywherePresent
