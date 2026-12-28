import Mathlib

namespace Arche.Lessons.Astra.ClaimsStraightLine1.Between
noncomputable section
open MeasureTheory ProbabilityTheory Set
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X Y : Ω → ℝ}

omit [IsProbabilityMeasure P] in
lemma product (h : IndepFun X Y P) {s t : Set ℝ} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    P.real (X ⁻¹' s ∩ Y ⁻¹' t) = P.real (X ⁻¹' s) * P.real (Y ⁻¹' t) := by
  simp only [Measure.real, h.measure_inter_preimage_eq_mul s t hs ht, ENNReal.toReal_mul]

theorem certificate (h : IndepFun X Y P) (hx : Measurable X) (hy : Measurable Y)
    (xp : P.real (X ⁻¹' Ioi 0) = 1/2) (xn : P.real (X ⁻¹' Iio 0) = 1/2)
    (yp : P.real (Y ⁻¹' Ioi 0) = 1/2) (yn : P.real (Y ⁻¹' Iio 0) = 1/2) (μ : ℝ) :
    P.real {ω | (μ+X ω < μ ∧ μ < μ+Y ω) ∨ (μ+Y ω < μ ∧ μ < μ+X ω)} = 1/2 := by
  have he : {ω | (μ+X ω < μ ∧ μ < μ+Y ω) ∨ (μ+Y ω < μ ∧ μ < μ+X ω)} =
      (X ⁻¹' Iio 0 ∩ Y ⁻¹' Ioi 0) ∪ (X ⁻¹' Ioi 0 ∩ Y ⁻¹' Iio 0) := by
    ext; simp [and_comm]
  rw [he, measureReal_union _ ((hx measurableSet_Ioi).inter (hy measurableSet_Iio)),
    product h measurableSet_Iio measurableSet_Ioi, product h measurableSet_Ioi measurableSet_Iio,
    xp,xn,yp,yn]
  · norm_num
  · exact disjoint_left.mpr fun ω ha hb => lt_asymm (show X ω < 0 from ha.1) hb.1
end
end Arche.Lessons.Astra.ClaimsStraightLine1.Between
