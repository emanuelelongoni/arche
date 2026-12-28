import Arche.Lessons.Astra.ClaimsStraightLine1.Between
namespace Arche.Lessons.Astra.ClaimsStraightLine1.Signs
open MeasureTheory ProbabilityTheory Set Between
theorem certificate {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (h : IndepFun X Y P)
    (sx : ∀ᵐ ω ∂P, X ω = 1 ∨ X ω = -1) (sy : ∀ᵐ ω ∂P, Y ω = 1 ∨ Y ω = -1)
    (xp : P.real (X ⁻¹' {1}) = 1/2) (yp : P.real (Y ⁻¹' {1}) = 1/2)
    (yn : P.real (Y ⁻¹' {-1}) = 1/2) :
    (∫ ω, (X ω + Y ω)*(X ω - Y ω) ∂P) = 0 ∧
    ¬ IndepFun (fun ω => X ω + Y ω) (fun ω => X ω - Y ω) P := by
  have zero : ∀ᵐ ω ∂P, (X ω + Y ω)*(X ω - Y ω) = 0 := by
    filter_upwards [sx,sy] with ω a b
    rcases a with a|a <;> rcases b with b|b <;> norm_num [a,b]
  constructor
  · exact (integral_congr_ae zero).trans (integral_zero Ω ℝ)
  intro hi
  let S := fun ω => X ω + Y ω
  let D := fun ω => X ω - Y ω
  have pos (Z : Ω → ℝ) (y : ℝ) (hy : P.real (Y ⁻¹' {y}) = 1/2)
      (hz : ∀ ω, X ω = 1 → Y ω = y → Z ω = 2) : 0 < P.real (Z ⁻¹' {2}) := by
    have sub : X ⁻¹' {1} ∩ Y ⁻¹' {y} ⊆ Z ⁻¹' {2} := fun ω a => hz ω a.1 a.2
    apply lt_of_lt_of_le _ (measureReal_mono sub)
    rw [product h (measurableSet_singleton _) (measurableSet_singleton _),xp,hy]
    norm_num
  have z : P (S ⁻¹' {2} ∩ D ⁻¹' {2}) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [zero] with ω hw
    change ¬ (X ω + Y ω = 2 ∧ X ω - Y ω = 2)
    rintro ⟨h₁,h₂⟩
    rw [h₁,h₂] at hw
    norm_num at hw
  have e : P.real (S ⁻¹' {2} ∩ D ⁻¹' {2}) = 0 := by simp [Measure.real,z]
  rw [product (show IndepFun S D P from hi) (measurableSet_singleton _) (measurableSet_singleton _)] at e
  exact (mul_pos (pos S 1 yp (by intros; unfold S; linarith))
    (pos D (-1) yn (by intros; unfold D; linarith))).ne' e

end Arche.Lessons.Astra.ClaimsStraightLine1.Signs
