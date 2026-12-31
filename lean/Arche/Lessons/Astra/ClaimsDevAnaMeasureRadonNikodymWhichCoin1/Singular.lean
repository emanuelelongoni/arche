import Arche.Lessons.Astra.AnaDensityAnalysis3.Coins

open MeasureTheory
open Arche.Lessons.Astra.AnaDensityAnalysis3.Coins

namespace Arche.Lessons.Astra.ClaimsDevAnaMeasureRadonNikodymWhichCoin1.Singular

/-- On the space of infinite binary sequences, the strong law separates
any two distinct biases, even when one or both are deterministic. -/
theorem certificate {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {p q : ℝ} (hne : p ≠ q) (hp : Coin P p) (hq : Coin Q q) :
    MeasurableSet (typical q) ∧ P (typical q) = 0 ∧ Q (typical q) = 1 ∧ P ⟂ₘ Q := by
  have hm := typical_meas q
  have hz := zero_other hp hne
  exact ⟨hm, hz, (mem_ae_iff_prob_eq_one hm).mp (law hq),
    ⟨typical q, hm, hz, mem_ae_iff.mp (law hq)⟩⟩

end Arche.Lessons.Astra.ClaimsDevAnaMeasureRadonNikodymWhichCoin1.Singular
