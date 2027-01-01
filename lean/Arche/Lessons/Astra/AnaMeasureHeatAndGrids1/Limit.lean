import Arche.Lessons.Astra.AnaMeasureHeatAndGrids1.Balls
import Arche.Lessons.Astra.AnaMeasureHeatAndGrids1.Image
import Arche.Lessons.Astra.AnaMeasureHeatAndGrids1.Closed

/-! A weak limit on every nonempty compact metric space, by the five steps of ana.measure.weak-limit.proof. -/

namespace Arche.Lessons.Astra.AnaMeasureHeatAndGrids1.Limit

open Set MeasureTheory Filter Topology Shared
open scoped Classical
noncomputable section

open scoped ENNReal

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

/-- Part (a) includes the pushforward formula on each Borel set.
Part (b) concerns any subsequence satisfying the integral hypothesis. -/
theorem certificate [CompactSpace X] [Nonempty X] [BorelSpace X]
    (μ : ℕ → Measure X) (hμ : ∀ n, IsProbabilityMeasure (μ n)) :
    (∃ (k : ℕ → ℕ) (ν : Measure X), StrictMono k ∧ IsProbabilityMeasure ν ∧
      (∀ f : X → ℝ, Continuous f →
        Tendsto (fun i => ∫ x, f x ∂μ (k i)) atTop (𝓝 (∫ x, f x ∂ν))) ∧
      ∃ h : ℝ → X, Measurable h ∧ ν = (volume.restrict (Ico (0:ℝ) 1)).map h ∧
        ∀ E : Set X, MeasurableSet E → ν E = volume (h ⁻¹' E ∩ Ico (0:ℝ) 1)) ∧
    (∀ (k : ℕ → ℕ) (_ : StrictMono k) (ν : Measure X), IsProbabilityMeasure ν →
      (∀ f : X → ℝ, Continuous f →
        Tendsto (fun i => ∫ x, f x ∂μ (k i)) atTop (𝓝 (∫ x, f x ∂ν))) →
      ∀ F : Set X, IsClosed F →
        limsup (fun i => μ (k i) F) atTop ≤ ν F ∧ ((∀ i, μ (k i) F = 1) → ν F = 1)) := by
  constructor
  · let z := Classical.arbitrary X
    obtain ⟨P,_⟩ := Balls.first (fun _ => z) fun n => Metric.ball_subset_ball
      (div_le_div_of_nonneg_right (one_div_le_one_div_of_le (by positivity)
        (by push_cast; linarith)) (by norm_num))
    obtain ⟨k,h,hk,hh,weak⟩ := Image.law P μ hμ
    exact ⟨k,Image.length.map h,hk,(Image.push hh).1,weak,h,hh,rfl,(Image.push hh).2⟩
  · intro k _ ν hν hw F hF
    exact Closed.bound (μ ∘ k) ν (fun i => hμ (k i)) hν hw F hF

end

end Arche.Lessons.Astra.AnaMeasureHeatAndGrids1.Limit
