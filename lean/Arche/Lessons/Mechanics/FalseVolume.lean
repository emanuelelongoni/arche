import Arche.Lessons.Mechanics.Shared
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
A real 4 by 4 matrix with determinant 1 need not preserve a nondegenerate alternating form.
In the plane, symplectic is the same as determinant 1.
-/

open Matrix

namespace Arche.Lessons.Mechanics.FalseVolume

open Shared

/-- The refuted claim, geo.mechanics.false-volume. -/
def Claim : Prop :=
  ∀ A : Matrix (Fin 4) (Fin 4) ℝ, A.det = 1 → ∃ β : LinearMap.BilinForm ℝ (Fin 4 → ℝ),
    β.IsAlt ∧ β.Nondegenerate ∧ ∀ x y, β (A *ᵥ x) (A *ᵥ y) = β x y

/-- The entries `2, 2, 2, 1/8` on the diagonal. -/
noncomputable def entries : Fin 4 → ℝ := ![2, 2, 2, 1 / 8]

lemma det_eq : (diagonal entries).det = 1 := by
  rw [det_diagonal, Fin.prod_univ_four]
  norm_num [entries]

/-- The vector `e_i` goes to `d_i e_i`. -/
lemma map_basis (i : Fin 4) :
    diagonal entries *ᵥ Pi.single i 1 = entries i • (Pi.single i 1 : Fin 4 → ℝ) := by
  ext j
  rw [mulVec_diagonal]
  rcases eq_or_ne j i with rfl | h <;> simp [*]

lemma two : ∀ k : Fin 4, k ≠ 3 → entries k = 2 := by
  intro k hk
  fin_cases k <;> simp_all [entries]

/-- An alternating form that is preserved by the matrix is zero. -/
lemma preserved_eq_zero {β : LinearMap.BilinForm ℝ (Fin 4 → ℝ)} (alt : β.IsAlt)
    (h : ∀ x y, β (diagonal entries *ᵥ x) (diagonal entries *ᵥ y) = β x y) : β = 0 := by
  let e : Fin 4 → Fin 4 → ℝ := fun i => Pi.single i 1
  -- `β(e_i, e_j) = d_i d_j β(e_i, e_j)`
  have scale : ∀ i j, β (e i) (e j) = entries i * (entries j * β (e i) (e j)) := by
    intro i j
    conv_lhs => rw [← h, map_basis, map_basis]
    simp [e, mul_left_comm]
  -- the factor is `4` for `i, j ≤ 3`
  have first : ∀ i j : Fin 4, i ≠ 3 → j ≠ 3 → β (e i) (e j) = 0 := by
    intro i j hi hj
    have := scale i j
    rw [two i hi, two j hj] at this
    linarith
  -- the factor is `1/4` for `i ≤ 3`, `j = 4`
  have last : ∀ i : Fin 4, i ≠ 3 → β (e i) (e 3) = 0 := by
    intro i hi
    have := scale i 3
    rw [two i hi, show entries 3 = 1 / 8 from rfl] at this
    linarith
  refine LinearMap.BilinForm.ext_basis (Pi.basisFun ℝ (Fin 4)) fun i j => ?_
  rw [Pi.basisFun_apply, Pi.basisFun_apply]
  change β (e i) (e j) = 0
  by_cases hi : i = 3 <;> by_cases hj : j = 3
  · rw [hi, hj]
    exact alt _
  · rw [hi, ← neg_eq_zero, alt.neg_eq]
    exact last j hj
  · rw [hj]
    exact last i hi
  · exact first i j hi hj

/-- The first sentence under "What is true": in the plane, symplectic means determinant 1. -/
theorem plane (A : Matrix (Ix 1) (Ix 1) ℝ) : Symplectic A ↔ A.det = 1 := by
  have key : ∀ x y, omega (A *ᵥ x) (A *ᵥ y) = A.det * omega x y := by
    intro x y
    have hd : A.det = A (.inl 0) (.inl 0) * A (.inr 0) (.inr 0) -
        A (.inl 0) (.inr 0) * A (.inr 0) (.inl 0) := by
      rw [← det_submatrix_equiv_self finSumFinEquiv.symm, det_fin_two]
      rfl
    rw [omega_eq, omega_eq, hd]
    simp [mulVec, dotProduct, Fintype.sum_sum_type]
    ring
  constructor
  · intro h
    have := h (Pi.single (.inl 0) 1) (Pi.single (.inr 0) 1)
    rw [key] at this
    simpa [omega_eq] using this
  · intro h x y
    rw [key, h, one_mul]

/-- geo.mechanics.false-volume.witness. The diagonal matrix with the entries `2, 2, 2, 1/8` has
the determinant 1, and the only alternating form that it preserves is 0. So the claim is false.
In the plane a matrix is symplectic if and only if its determinant is 1. -/
theorem witness :
    ((diagonal entries).det = 1 ∧ ∀ β : LinearMap.BilinForm ℝ (Fin 4 → ℝ), β.IsAlt →
      (∀ x y, β (diagonal entries *ᵥ x) (diagonal entries *ᵥ y) = β x y) → β = 0) ∧
    ¬ Claim ∧ ∀ A : Matrix (Ix 1) (Ix 1) ℝ, Symplectic A ↔ A.det = 1 := by
  refine ⟨⟨det_eq, fun β => preserved_eq_zero⟩, fun claim => ?_, plane⟩
  obtain ⟨β, alt, nondeg, h⟩ := claim _ det_eq
  rw [preserved_eq_zero alt h] at nondeg
  have : (Pi.single 0 1 : Fin 4 → ℝ) = 0 := nondeg.1 _ fun _ => rfl
  simpa using congrFun this 0

end Arche.Lessons.Mechanics.FalseVolume
