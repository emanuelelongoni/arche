import Arche.Lessons.First.W5Linearise.Determinant
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Topology.Algebra.Module.FiniteDimension

set_option autoImplicit false

/-!
Shared lemmas for the claims of `dev.ana.linearise.determinant.percents-add`. The certificate of the
atom `ana.linearise.determinant` speaks of bounded linear maps and of its own series for the
exponential. Here its results are carried over to Mathlib's exponential and to matrices.
-/

namespace Arche.Developments.PercentsAdd

open Arche.Lessons.First.W5Operators
open Arche.Lessons.First.W5Linearise

section Maps
variable {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]

/-- The sum of the series `∑ Aᵏ/k!` is Mathlib's exponential. -/
theorem exp_eq (A : V →L[𝕜] V) : Exponential.exp A = NormedSpace.exp A := by
  rw [NormedSpace.exp_eq_tsum 𝕜]
  rfl

/-- `det(e^A) = e^(tr A)` for linear maps, with Mathlib's exponential. -/
theorem det_exp [FiniteDimensional 𝕜 V] (A : V →L[𝕜] V) :
    Determinant.det (NormedSpace.exp A) = NormedSpace.exp (Determinant.tr A) := by
  rw [← exp_eq, Determinant.det_exp]

end Maps

section Matrices
variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

/-- The bounded linear map of a matrix, in the standard basis. -/
noncomputable def toMap : Matrix (Fin n) (Fin n) 𝕜 ≃ₐ[𝕜] ((Fin n → 𝕜) →L[𝕜] (Fin n → 𝕜)) :=
  Matrix.toLinAlgEquiv'.trans (Module.End.toContinuousLinearMap (Fin n → 𝕜))

theorem det_toMap (A : Matrix (Fin n) (Fin n) 𝕜) : Determinant.det (toMap A) = A.det :=
  Matrix.det_mulVecLin A

theorem tr_toMap (A : Matrix (Fin n) (Fin n) 𝕜) : Determinant.tr (toMap A) = A.trace :=
  Matrix.trace_mulVecLin_eq A

theorem continuous_toMap :
    Continuous (toMap : Matrix (Fin n) (Fin n) 𝕜 → (Fin n → 𝕜) →L[𝕜] (Fin n → 𝕜)) :=
  (toMap (𝕜 := 𝕜) (n := n)).toLinearMap.continuous_of_finiteDimensional

/-- `det(e^A) = e^(tr A)` for matrices. -/
theorem matrix_det_exp (A : Matrix (Fin n) (Fin n) 𝕜) :
    (NormedSpace.exp A).det = NormedSpace.exp A.trace := by
  open scoped Matrix.Norms.Operator in
  rw [← det_toMap, ← tr_toMap, ← det_exp]
  exact congrArg _ (NormedSpace.map_exp (toMap (𝕜 := 𝕜) (n := n)) continuous_toMap A)

open scoped Matrix.Norms.Operator in
/-- The derivative of `det` at an invertible matrix. -/
theorem matrix_at_invertible {A : Matrix (Fin n) (Fin n) 𝕜} (hA : IsUnit A) :
    ∃ L : Matrix (Fin n) (Fin n) 𝕜 →L[𝕜] 𝕜,
      HasFDerivAt (fun X : Matrix (Fin n) (Fin n) 𝕜 => X.det) L A ∧
      ∀ H, L H = A.det * (A⁻¹ * H).trace := by
  have hd := (Matrix.isUnit_iff_isUnit_det A).1 hA
  let e : Matrix (Fin n) (Fin n) 𝕜 →L[𝕜] ((Fin n → 𝕜) →L[𝕜] (Fin n → 𝕜)) :=
    ⟨(toMap (𝕜 := 𝕜) (n := n)).toLinearMap, continuous_toMap⟩
  have h := Determinant.at_invertible (A := toMap A) (B := toMap A⁻¹)
    (by rw [← map_mul, Matrix.mul_nonsing_inv A hd, map_one])
    (by rw [← map_mul, Matrix.nonsing_inv_mul A hd, map_one])
  refine ⟨_, (HasFDerivAt.comp A (f := e) h e.hasFDerivAt).congr_of_eventuallyEq
    (.of_forall fun X => (det_toMap X).symm), fun H => ?_⟩
  change Determinant.det (toMap A) * Determinant.tr (toMap A⁻¹ * toMap H) = _
  rw [← map_mul, det_toMap, tr_toMap]

end Matrices

end Arche.Developments.PercentsAdd
