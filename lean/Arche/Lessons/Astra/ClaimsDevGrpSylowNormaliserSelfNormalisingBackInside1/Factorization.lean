import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevGrpSylowNormaliserSelfNormalisingBackInside1.Factorization

open InnerProductSpace

theorem certificate {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsUnit A) :
    ∃ Q R : Matrix (Fin n) (Fin n) ℝ, Q ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
      IsUnit R ∧ R.IsUpperTriangular ∧ A = Q * R := by
  let f (j : Fin n) : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i => A i j)
  let a := EuclideanSpace.basisFun (Fin n) ℝ
  have dim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Fintype.card (Fin n) :=
    finrank_euclideanSpace
  let b := gramSchmidtOrthonormalBasis dim f
  let Q := a.toBasis.toMatrix b
  let R := b.toBasis.toMatrix f
  have dec : A = Q * R := by
    change A = a.toBasis.toMatrix b.toBasis * b.toBasis.toMatrix f
    rw [Module.Basis.toMatrix_mul_toMatrix]
    rfl
  refine ⟨Q, R, a.toMatrix_orthonormalBasis_mem_orthogonal b, ?_,
    gramSchmidtOrthonormalBasis_inv_isUpperTriangular dim f, dec⟩
  rw [dec, Matrix.isUnit_iff_isUnit_det, Matrix.det_mul] at hA
  rw [Matrix.isUnit_iff_isUnit_det]
  exact ((Commute.all Q.det R.det).isUnit_mul_iff.mp hA).2

end Arche.Lessons.Astra.ClaimsDevGrpSylowNormaliserSelfNormalisingBackInside1.Factorization
