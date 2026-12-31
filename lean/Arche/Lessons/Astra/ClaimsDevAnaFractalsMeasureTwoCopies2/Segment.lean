import Mathlib
import Arche.Lessons.Fractals.Cantor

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

theorem raise_by_stretching :
    ¬ ∃ f : cantorSet → Icc (0:ℝ) 1, Function.Surjective f ∧ LipschitzWith 1000 f := by
  rintro ⟨f,hs,hf⟩
  let g := fun x => (f x : ℝ)
  have e : range g = Icc (0:ℝ) 1 := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact (f y).property
    · intro h
      obtain ⟨y,hy⟩ := hs ⟨x,h⟩
      exact ⟨y,congrArg Subtype.val hy⟩
  have dim : dimH (Icc (0:ℝ) 1) = 1 := by
    rw [Real.dimH_of_nonempty_interior,Module.finrank_self,Nat.cast_one]
    rw [interior_Icc]
    exact nonempty_Ioo.mpr zero_lt_one
  have gl : LipschitzWith 1000 g := fun x y => hf x y
  have a := gl.dimH_range_le
  rw [e,dim,← isometry_subtypeVal.dimH_image, image_univ,Subtype.range_val,
    Arche.Lessons.Fractals.Cantor.cantor.2.2] at a
  have lt : Real.log 2 / Real.log 3 < 1 := by
    rw [div_lt_one (Real.log_pos (by norm_num))]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have b := ENNReal.toReal_mono ENNReal.ofReal_ne_top a
  rw [ENNReal.toReal_one,ENNReal.toReal_ofReal (by positivity)] at b
  exact lt.not_ge b

end Arche.Lessons.Astra.ClaimsDevAnaFractalsMeasureTwoCopies2.Segment
