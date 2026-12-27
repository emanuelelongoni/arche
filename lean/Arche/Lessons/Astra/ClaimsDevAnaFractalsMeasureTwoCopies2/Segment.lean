import Mathlib

open Set MeasureTheory MeasureTheory.Measure Metric
open scoped ENNReal NNReal
namespace Arche.Lessons.Astra.ClaimsDevAnaFractalsMeasureTwoCopies2.Segment

theorem sizes_of_a_segment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (x y : E) (h : dist x y = 1) :
    μH[1/2] (segment ℝ x y) = ∞ ∧ μH[1/2] (segment ℝ x y) ≠ 1 ∧
    μH[1] (segment ℝ x y) = 1 ∧ μH[2] (segment ℝ x y) = 0 := by
  have length : μH[1] (segment ℝ x y) = 1 := by
    rw [hausdorffMeasure_segment,edist_dist,h,ENNReal.ofReal_one]
  have low := (hausdorffMeasure_zero_or_top (by norm_num : (1/2:ℝ) < 1)
    (segment ℝ x y)).resolve_left (by rw [length]; simp)
  exact ⟨low,by rw [low]; simp,length,
    (hausdorffMeasure_zero_or_top (by norm_num : (1:ℝ) < 2) _).resolve_right (by rw [length]; simp)⟩

end Arche.Lessons.Astra.ClaimsDevAnaFractalsMeasureTwoCopies2.Segment
