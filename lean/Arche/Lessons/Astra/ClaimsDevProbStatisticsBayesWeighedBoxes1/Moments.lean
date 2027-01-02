import Arche.Lessons.Statistics.DeFinettiFrequencies

namespace Arche.Lessons.Astra.ClaimsDevProbStatisticsBayesWeighedBoxes1.Moments

open MeasureTheory Filter Topology
open Arche.Lessons.Statistics.SharedB Arche.Lessons.Statistics.DeFinettiFrequencies

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → Fin 2}

/-- The observations are numbered from zero, so a and b concern X 0 and X 1.
Exchangeability here is the invariance of the probabilities of all finite words.
The frequency calculation counts equal and unequal index pairs separately. -/
theorem m3 (hm : ∀ i, Measurable (X i)) (he : Exchangeable P X) :
    let a := ∫ ω, ((X 0 ω : ℕ) : ℝ) ∂P
    let b := ∫ ω, ((X 0 ω : ℕ) : ℝ) * ((X 1 ω : ℕ) : ℝ) ∂P
    (∀ m n : ℕ, 1 ≤ m → m ≤ n →
      (∫ ω, (freq X m ω - freq X n ω)^2 ∂P) = (a-b) * (1 / m - 1 / n)) ∧
    (∫ ω, (freq X 1 ω - freq X 2 ω)^2 ∂P) = (a-b)/2 ∧
    ∃ Y : Ω → unitInterval, Measurable Y ∧
      Tendsto (fun n => ∫ ω, (freq X n ω - Y ω)^2 ∂P) atTop (𝓝 0) := by
  intro a b
  refine ⟨fun _ _ h₁ h₂ => difference hm he h₁ h₂, ?_, ?_⟩
  · rw [difference hm he (by decide) (by decide)]
    change (a-b) * (1 / (↑(1 : ℕ) : ℝ) - 1 / (↑(2 : ℕ) : ℝ)) = (a-b)/2
    push_cast
    ring
  · obtain ⟨Y,hy,hl,_⟩ := limit hm he
    exact ⟨Y,hy,hl⟩

end Arche.Lessons.Astra.ClaimsDevProbStatisticsBayesWeighedBoxes1.Moments
