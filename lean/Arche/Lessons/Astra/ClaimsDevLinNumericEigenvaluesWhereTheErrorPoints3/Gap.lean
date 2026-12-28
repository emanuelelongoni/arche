import Arche.Lessons.Astra.ClaimsDevLinNumericEigenvaluesWhereTheErrorPoints1.Polynomials

namespace Arche.Lessons.Astra.ClaimsDevLinNumericEigenvaluesWhereTheErrorPoints3.Gap
open Matrix

theorem certificate (a c d u v : ℝ) (had : a ≥ d) (huv : u > v)
    (hu : Module.End.HasEigenvalue (!![a,c;c,d]).mulVecLin u)
    (hv : Module.End.HasEigenvalue (!![a,c;c,d]).mulVecLin v) :
    c^2 / (u-v) ≤ u-a ∧ u-a ≤ 2*c^2 / (u-v) := by
  obtain ⟨ha, h, e⟩ := Arche.Lessons.Astra.ClaimsDevLinNumericEigenvaluesWhereTheErrorPoints1.Polynomials.diagonalError a c d u v had huv hu hv
  have hp : 0 < u-v := by linarith
  have ht : 0 ≤ u-a := by rw [h,e]; exact div_nonneg (sq_nonneg _) (by linarith)
  have he := (eq_div_iff (by linarith : a-v ≠ 0)).mp (h.trans e)
  rw [div_le_iff₀ hp, le_div_iff₀ hp]
  constructor
  · nlinarith [sq_nonneg (u-a)]
  · nlinarith [mul_nonneg ht (show 0 ≤ 2*(a-v)-(u-v) by linarith)]

end Arche.Lessons.Astra.ClaimsDevLinNumericEigenvaluesWhereTheErrorPoints3.Gap
