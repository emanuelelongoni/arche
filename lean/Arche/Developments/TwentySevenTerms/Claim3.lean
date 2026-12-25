import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Block

set_option autoImplicit false

namespace Arche.Developments.TwentySevenTerms.Claim3

/-!
Certificate for the claim `m3` of `dev.lin.det.unique.twenty-seven-terms`, stated in the section
"Compare at one place".

The entry in row `i` and column `j` is `A i j`. `Matrix.fromBlocks A B C D` is the matrix with the
blocks `A B` in the upper row and `C D` in the lower row.
-/

/-- The claim `m3`. -/
theorem certificate {R : Type*} [CommRing R] :
    -- two volumes that agree at the unit columns are equal
    (∀ (n : ℕ) (f g : (Fin n → R) [⋀^Fin n]→ₗ[R] R),
      f (fun j => Pi.single j 1) = g (fun j => Pi.single j 1) → f = g) ∧
    -- a multiple of the column `k` is added to the column `j`
    (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) R) (j k : Fin n) (c : R), j ≠ k →
      (A.updateCol j fun i => A i j + c * A i k).det = A.det) ∧
    -- blocks
    (∀ (m n : ℕ) (C : Matrix (Fin m) (Fin n) R) (D : Matrix (Fin n) (Fin n) R),
      (Matrix.fromBlocks 1 C 0 D).det =
        (Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) R) 0 0 D).det ∧
      (Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) R) 0 0 D).det = D.det) ∧
    -- only zeros below the diagonal
    (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) R), (∀ i j, j < i → A i j = 0) →
      A.det = ∏ i, A i i) ∧
    -- the transpose
    (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) R), A.transpose.det = A.det) := by
  refine ⟨fun n f g h => ?_, fun n A j k c hjk => ?_, fun m n C D => ?_, fun n A h => ?_,
    fun n A => A.det_transpose⟩
  · have unit : (fun j => Pi.single j 1 : Fin n → Fin n → R) = Pi.basisFun R (Fin n) := by
      funext j; simp
    rw [unit] at h
    rw [f.eq_smul_basis_det (Pi.basisFun R (Fin n)), g.eq_smul_basis_det (Pi.basisFun R (Fin n)), h]
  · exact Matrix.det_updateCol_add_smul_self A hjk c
  · simp [Matrix.det_fromBlocks_zero₂₁]
  · exact Matrix.det_of_isUpperTriangular fun i j hij => h i j hij

end Arche.Developments.TwentySevenTerms.Claim3
