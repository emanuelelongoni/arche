import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevLinNumericEigenvaluesWhereTheErrorPoints1.Polynomials
open Matrix Polynomial

theorem companions {K : Type*} [CommRing K] (p q a b c : K) :
    (!![0,-q;1,-p]).charpoly = X^2 + C p * X + C q ∧
    (!![0,0,-c;1,0,-b;0,1,-a]).charpoly = X^3 + C a * X^2 + C b * X + C c := by
  constructor
  · simp [Matrix.charpoly, det_fin_two]
    ring
  · simp [Matrix.charpoly, det_fin_three]
    ring

theorem diagonalError (a c d u v : ℝ) (had : a ≥ d) (huv : u > v)
    (hu : Module.End.HasEigenvalue (!![a,c;c,d]).mulVecLin u)
    (hv : Module.End.HasEigenvalue (!![a,c;c,d]).mulVecLin v) :
    a > v ∧ u - a = d - v ∧ d - v = c^2 / (a - v) := by
  have eq (x : ℝ) (h : Module.End.HasEigenvalue (!![a,c;c,d]).mulVecLin x) :
      (x-a)*(x-d) - c*c = 0 := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_mulVecLin] at h
    simpa [Polynomial.IsRoot, Matrix.charpoly, det_fin_two] using h
  have h := eq v hv
  have tr : u + v - a - d = 0 := by
    apply (mul_eq_zero.mp (show (u-v)*(u+v-a-d) = 0 by linarith [eq u hu])).resolve_left
    linarith
  have ha : a > v := by linarith
  exact ⟨ha, by linarith, (eq_div_iff (by linarith : a-v ≠ 0)).mpr (by linarith)⟩
end Arche.Lessons.Astra.ClaimsDevLinNumericEigenvaluesWhereTheErrorPoints1.Polynomials
