import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

set_option autoImplicit false

namespace Arche.Developments.TwoTables.Claim5

open Matrix Module

/-!
Certificate for the claim `m5` of `dev.lin.bases.matrix.two-tables`, stated in the section "No basis
is the first". A basis with `n` vectors in a fixed order is a `Basis (Fin n) K V`, and `K^n` is
`Fin n → K`. The function `fun i => M i j` is the `j`-th column of `M`.
-/

/-- The matrix whose `j`-th column is the `j`-th vector of the basis `b` of `K^n`. -/
noncomputable def columns {K : Type*} [Field K] {n : ℕ} (b : Basis (Fin n) K (Fin n → K)) :
    Matrix (Fin n) (Fin n) K :=
  fun i j => b j i

/-- `P` has in its `j`-th column the coordinates of `b' j` exactly when it is the matrix of the
coordinates that Mathlib calls `b.toMatrix b'`. -/
theorem eq_toMatrix_iff {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {n : ℕ}
    (b b' : Basis (Fin n) K V) (P : Matrix (Fin n) (Fin n) K) :
    (∀ j, b' j = ∑ i, P i j • b i) ↔ P = b.toMatrix b' := by
  constructor
  · intro h
    ext i j
    rw [Basis.toMatrix_apply, h j, Basis.repr_sum_self]
  · rintro rfl j
    exact (b.sum_toMatrix_smul_self b' j).symm

/-- The matrix that leads from one basis to another is invertible. -/
theorem isUnit_toMatrix {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {n : ℕ}
    (b b' : Basis (Fin n) K V) : IsUnit (b.toMatrix b') :=
  IsUnit.of_mul_eq_one _ (b.toMatrix_mul_toMatrix_flip b')

/-- The matrix with the vectors of a basis as columns is invertible. -/
theorem isUnit_columns {K : Type*} [Field K] {n : ℕ} (b : Basis (Fin n) K (Fin n → K)) :
    IsUnit (columns b) := by
  have h : columns b = (Pi.basisFun K (Fin n)).toMatrix b := by
    ext i j
    simp [columns, Basis.toMatrix_apply]
  rw [h]
  exact isUnit_toMatrix _ _

/-- The columns of an invertible matrix are a basis. -/
theorem exists_basis {K : Type*} [Field K] {n : ℕ} {M : Matrix (Fin n) (Fin n) K}
    (hM : IsUnit M) : ∃ b : Basis (Fin n) K (Fin n → K), columns b = M := by
  refine ⟨(Pi.basisFun K (Fin n)).map (Matrix.toLin'OfInv
    (Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).1 hM))
    (Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).1 hM))), ?_⟩
  ext i j
  simp only [columns, Basis.map_apply, Pi.basisFun_apply]
  change (M *ᵥ Pi.single j 1) i = M i j
  simp

/-- The claim `m5`, for every field `K` and every number `n`, also `n = 0`. -/
theorem certificate (K : Type*) [Field K] (n : ℕ) :
    -- between two ordered bases there is exactly one matrix, and it is invertible
    (∀ (V : Type*) [AddCommGroup V] [Module K V] (b b' : Basis (Fin n) K V),
      (∃! P : Matrix (Fin n) (Fin n) K, ∀ j, b' j = ∑ i, P i j • b i) ∧
      ∀ P : Matrix (Fin n) (Fin n) K, (∀ j, b' j = ∑ i, P i j • b i) → IsUnit P) ∧
    -- a matrix is invertible exactly when its columns are a basis of `K^n`
    (∀ M : Matrix (Fin n) (Fin n) K,
      IsUnit M ↔ ∃ b : Basis (Fin n) K (Fin n → K), ∀ j, b j = fun i => M i j) ∧
    -- taking the vectors as columns is a one to one correspondence between the ordered bases of
    -- `K^n` and the invertible matrices
    (∃ e : Basis (Fin n) K (Fin n → K) ≃ GL (Fin n) K,
      ∀ b i j, (e b : Matrix (Fin n) (Fin n) K) i j = b j i) := by
  refine ⟨fun V _ _ b b' => ⟨⟨b.toMatrix b', (eq_toMatrix_iff b b' _).2 rfl,
    fun P hP => (eq_toMatrix_iff b b' P).1 hP⟩, fun P hP => ?_⟩, fun M => ⟨fun hM => ?_, ?_⟩, ?_⟩
  · rw [(eq_toMatrix_iff b b' P).1 hP]
    exact isUnit_toMatrix b b'
  · obtain ⟨b, rfl⟩ := exists_basis hM
    exact ⟨b, fun j => rfl⟩
  · rintro ⟨b, hb⟩
    have h : M = columns b := by
      ext i j
      exact (congrFun (hb j) i).symm
    rw [h]
    exact isUnit_columns b
  · refine ⟨Equiv.ofBijective (fun b => (isUnit_columns b).unit) ⟨fun b b' h => ?_, fun M => ?_⟩,
      fun b i j => rfl⟩
    · have h' : columns b = columns b' := congrArg Units.val h
      refine Basis.eq_of_apply_eq fun j => ?_
      ext i
      exact congrFun (congrFun h' i) j
    · obtain ⟨b, hb⟩ := exists_basis M.isUnit
      exact ⟨b, Units.ext hb⟩

end Arche.Developments.TwoTables.Claim5
