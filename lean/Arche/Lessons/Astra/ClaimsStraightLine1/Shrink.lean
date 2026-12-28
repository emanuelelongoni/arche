import Arche.Lessons.Statistics.SteinParadox

namespace Arche.Lessons.Astra.ClaimsStraightLine1.Shrink
open MeasureTheory Arche.Lessons.Statistics.SteinParadox

theorem certificate {d : ℕ} (hd : 3 ≤ d) (μ : Fin d → ℝ) :
    law μ 1 {0} = 0 ∧
    Integrable (fun y => 1 / nsq y) (law μ 1) ∧
    Integrable (fun y => ∑ i, (delta 1 y i - μ i)^2) (law μ 1) ∧
    (∫ y, ∑ i, (delta 1 y i - μ i)^2 ∂law μ 1) =
      d - (d - 2)^2 * ∫ y, 1 / nsq y ∂law μ 1 ∧
    (∫ y, ∑ i, (delta 1 y i - μ i)^2 ∂law μ 1) < d := by
  obtain ⟨hz,hi,_,hδ,he,hl,_⟩ := steinParadox hd zero_lt_one μ
  exact ⟨hz,hi,hδ,by simpa using he,by simpa using he.trans_lt hl⟩

end Arche.Lessons.Astra.ClaimsStraightLine1.Shrink
