import Arche.Lessons.CliffordAlgebras.Universal
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.RingTheory.MatrixAlgebra
import Mathlib.Data.Matrix.Composition
import Mathlib.LinearAlgebra.Matrix.Reindex

/-! Auxiliary lemmas for the certificates of `ring-clifford`: comparison of two algebras of one
dimension by a surjective homomorphism, and the dimension without a chosen basis. -/

namespace Arche.Lessons.CliffordAlgebras.SharedA

open CliffordAlgebra Module Universal

/-- A surjective homomorphism of algebras of the same positive finite dimension is an
isomorphism. -/
theorem equiv_of_surj {k A B : Type*} [Field k] [Ring A] [Ring B] [Algebra k A] [Algebra k B]
    (F : A →ₐ[k] B) (hF : Function.Surjective F) (h : finrank k A = finrank k B)
    (pos : 0 < finrank k A) : ∃ T : A ≃ₐ[k] B, ∀ x, T x = F x := by
  have : FiniteDimensional k A := FiniteDimensional.of_finrank_pos pos
  have : FiniteDimensional k B := FiniteDimensional.of_finrank_pos (h ▸ pos)
  have inj : Function.Injective F.toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h).2 hF
  exact ⟨AlgEquiv.ofBijective F ⟨inj, hF⟩, fun x => rfl⟩

/-- A homomorphism is surjective if its image contains the vectors that generate. -/
theorem surj_of_range {k A V : Type*} [Field k] [Ring A] [Algebra k A] [AddCommGroup V]
    [Module k V] {q : QuadraticForm k V} (F : A →ₐ[k] CliffordAlgebra q)
    (h : ∀ v, ι q v ∈ F.range) : Function.Surjective F := by
  intro x
  change x ∈ F.range
  induction x using CliffordAlgebra.induction with
  | algebraMap r => exact F.range.algebraMap_mem r
  | ι v => exact h v
  | mul a b ha hb => exact F.range.mul_mem ha hb
  | add a b ha hb => exact F.range.add_mem ha hb

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- Every quadratic space of finite dimension has an orthogonal basis. -/
theorem exists_ortho [FiniteDimensional k V] (h2 : (2 : k) ≠ 0) (q : QuadraticForm k V) :
    ∃ b : Basis (Fin (finrank k V)) k V, ∀ i j, i ≠ j → q.IsOrtho (b i) (b j) := by
  have := invertibleOfNonzero h2
  obtain ⟨b, hb⟩ := LinearMap.BilinForm.exists_orthogonal_basis
    (B := QuadraticMap.associated (R := k) q) ⟨QuadraticMap.associated_isSymm k q⟩
  exact ⟨b, fun i j h => QuadraticMap.associated_isOrtho.1 (hb h)⟩

/-- `dim C(V, q) = 2 ^ dim V`. -/
theorem finrank_clifford [FiniteDimensional k V] (h2 : (2 : k) ≠ 0) (q : QuadraticForm k V) :
    finrank k (CliffordAlgebra q) = 2 ^ finrank k V := by
  obtain ⟨b, hb⟩ := exists_ortho h2 q
  exact finrank_eq b hb

/-! ### Matrices and tensor products -/

section Matrices
open scoped TensorProduct
variable (A B : Type*) [Ring A] [Ring B] [Algebra ℝ A] [Algebra ℝ B]

/-- The algebra `M_m(A)`. -/
abbrev Mat (m : ℕ) (A : Type*) := Matrix (Fin m) (Fin m) A

/-- `A ⊗ M_m(ℝ) ≅ M_m(A)`. -/
noncomputable def tensorMat (m : ℕ) : A ⊗[ℝ] Mat m ℝ ≃ₐ[ℝ] Mat m A :=
  (matrixEquivTensor (Fin m) ℝ A).symm

/-- The division of a matrix into blocks. -/
noncomputable def blocks (m l : ℕ) : Matrix (Fin m × Fin l) (Fin m × Fin l) A ≃ₐ[ℝ] Mat (m * l) A :=
  Matrix.reindexAlgEquiv ℝ A finProdFinEquiv

/-- `M_m(A) ⊗ M_l(B) ≅ M_{ml}(A ⊗ B)`. -/
noncomputable def matTensorMat (m l : ℕ) : Mat m A ⊗[ℝ] Mat l B ≃ₐ[ℝ] Mat (m * l) (A ⊗[ℝ] B) :=
  (Matrix.kroneckerTMulAlgEquiv (Fin m) (Fin l) ℝ ℝ A B).trans (blocks _ m l)

/-- `M_m(A) ⊗ M_l(ℝ) ≅ M_{ml}(A)`. -/
noncomputable def matTensorReal (m l : ℕ) : Mat m A ⊗[ℝ] Mat l ℝ ≃ₐ[ℝ] Mat (m * l) A :=
  (matTensorMat A ℝ m l).trans (Algebra.TensorProduct.rid ℝ ℝ A).mapMatrix

/-- `M_m(M_l(A)) ≅ M_{ml}(A)`. -/
noncomputable def matMat (m l : ℕ) : Mat m (Mat l A) ≃ₐ[ℝ] Mat (m * l) A :=
  (Matrix.compAlgEquiv (Fin m) (Fin l) A ℝ).trans (blocks A m l)

/-- `M_m(A) ⊗ B ≅ M_m(A ⊗ B)`. -/
noncomputable def matTensor (m : ℕ) : Mat m A ⊗[ℝ] B ≃ₐ[ℝ] Mat m (A ⊗[ℝ] B) :=
  (Algebra.TensorProduct.congr (tensorMat A m).symm AlgEquiv.refl).trans <|
    (Algebra.TensorProduct.assoc ℝ ℝ ℝ A (Mat m ℝ) B).trans <|
      (Algebra.TensorProduct.congr AlgEquiv.refl (Algebra.TensorProduct.comm ℝ (Mat m ℝ) B)).trans <|
        (Algebra.TensorProduct.assoc ℝ ℝ ℝ A B (Mat m ℝ)).symm.trans (tensorMat (A ⊗[ℝ] B) m)

end Matrices

end Arche.Lessons.CliffordAlgebras.SharedA
