import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Arche.Developments.TwoTables.Claim4

open Matrix Module

/-!
Certificate for the claim `m4` of `dev.lin.bases.matrix.two-tables`, stated in the section "What
belongs to the map?".

`LinearMap.toMatrix b c T` is the matrix of `T` with respect to the basis `b` of the source and the
basis `c` of the target: its `j`-th column holds the coordinates of `T (b j)` in the basis `c`. The
matrix `Matrix.diagonal d` has the entries `d i` on the diagonal and 0 elsewhere.
-/

/-- The map `(x, y) ↦ (y, 0)` of the plane `K^2`. -/
def shift (K : Type*) [Field K] : (Fin 2 → K) →ₗ[K] (Fin 2 → K) where
  toFun v := ![v 1, 0]
  map_add' v w := by ext i; fin_cases i <;> simp
  map_smul' c v := by ext i; fin_cases i <;> simp

/-- The reflection of the opening on the pairs of rational numbers, given by its matrix. -/
def mirror : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) := Matrix.mulVecLin !![-3/5, 4/5; 4/5, 3/5]

/-- The square of the changed matrix is the changed square. -/
theorem conj_sq {n K : Type*} [Fintype n] [DecidableEq n] [Field K] (A P : Matrix n n K)
    (hP : IsUnit P) : (P⁻¹ * A * P) ^ 2 = P⁻¹ * A ^ 2 * P := by
  have h : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P ((Matrix.isUnit_iff_isUnit_det P).1 hP)
  calc (P⁻¹ * A * P) ^ 2 = P⁻¹ * A * (P * P⁻¹) * A * P := by simp only [pow_two, mul_assoc]
    _ = P⁻¹ * A ^ 2 * P := by rw [h, mul_one, pow_two, ← mul_assoc]

/-- The map `(x, y) ↦ (y, 0)` has in no basis a diagonal matrix. -/
theorem shift_not_diagonal {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (b : Basis ι K (Fin 2 → K)) (d : ι → K) :
    LinearMap.toMatrix b b (shift K) ≠ Matrix.diagonal d := by
  intro h
  have h2 : shift K ∘ₗ shift K = 0 := by
    ext i j
    fin_cases j <;> simp [shift]
  have hsq := LinearMap.toMatrix_comp b b b (shift K) (shift K)
  rw [h2, map_zero, h, Matrix.diagonal_mul_diagonal] at hsq
  have hd : Matrix.diagonal d = 0 := by
    ext i j
    have := congrFun (congrFun hsq i) i
    have hi : d i = 0 := by simpa using this
    by_cases hij : i = j
    · subst hij; simpa using hi
    · simp [hij]
  rw [hd, LinearEquiv.map_eq_zero_iff] at h
  have := congrFun (LinearMap.congr_fun h ![0, 1]) 0
  simp [shift] at this

/-- The mirror has over the rational numbers in no basis a diagonal matrix with entries 0 and 1. -/
theorem mirror_not_zero_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℚ (Fin 2 → ℚ)) (d : ι → ℚ) (hd : ∀ i, d i = 0 ∨ d i = 1) :
    LinearMap.toMatrix b b mirror ≠ Matrix.diagonal d := by
  intro h
  have hsq := LinearMap.toMatrix_comp b b b mirror mirror
  have hdd : (fun i => d i * d i) = d := by
    ext i
    rcases hd i with h | h <;> simp [h]
  rw [h, Matrix.diagonal_mul_diagonal, hdd, ← h] at hsq
  have := congrFun (LinearMap.congr_fun ((LinearMap.toMatrix b b).injective hsq) ![1, 0]) 0
  norm_num [mirror, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at this

/-- The claim `m4`, for every field `K`; the last part is about the rational numbers. -/
theorem certificate (K : Type*) [Field K] :
    -- squares of matrices that belong to the same map, for all sizes
    (∀ (n : ℕ) (A P : Matrix (Fin n) (Fin n) K), IsUnit P →
      (P⁻¹ * A * P) ^ 2 = P⁻¹ * A ^ 2 * P ∧
      (A ^ 2 = 0 → (P⁻¹ * A * P) ^ 2 = 0) ∧
      (A ^ 2 = A → (P⁻¹ * A * P) ^ 2 = P⁻¹ * A * P) ∧
      (A ^ 2 = 1 → (P⁻¹ * A * P) ^ 2 = 1)) ∧
    -- `T (x, y) = (y, 0)`, and in no basis its matrix is diagonal
    (∀ x y : K, shift K ![x, y] = ![y, 0]) ∧
    (¬ ∃ (b : Basis (Fin 2) K (Fin 2 → K)) (d : Fin 2 → K),
      LinearMap.toMatrix b b (shift K) = Matrix.diagonal d) ∧
    -- with two different bases its matrix has one 1 on the diagonal and 0 elsewhere
    (∃ b c : Basis (Fin 2) K (Fin 2 → K),
      (b 0 = ![0, 1] ∧ b 1 = ![1, 0]) ∧ (c 0 = ![1, 0] ∧ c 1 = ![0, 1]) ∧
      LinearMap.toMatrix b c (shift K) = !![1, 0; 0, 0]) ∧
    -- the mirror over the rational numbers: the images of the standard basis, and in no basis its
    -- matrix is diagonal with entries 0 and 1 only
    (mirror ![1, 0] = ![-3/5, 4/5] ∧ mirror ![0, 1] = ![4/5, 3/5]) ∧
    (¬ ∃ (b : Basis (Fin 2) ℚ (Fin 2 → ℚ)) (d : Fin 2 → ℚ),
      (∀ i, d i = 0 ∨ d i = 1) ∧ LinearMap.toMatrix b b mirror = Matrix.diagonal d) := by
  refine ⟨fun n A P hP => ⟨conj_sq A P hP, fun h => ?_, fun h => ?_, fun h => ?_⟩, fun x y => ?_,
    fun ⟨b, d, h⟩ => shift_not_diagonal b d h,
    ⟨(Pi.basisFun K (Fin 2)).reindex (Equiv.swap 0 1), Pi.basisFun K (Fin 2), ⟨?_, ?_⟩, ⟨?_, ?_⟩,
      ?_⟩, ⟨?_, ?_⟩, fun ⟨b, d, hd, h⟩ => mirror_not_zero_one b d hd h⟩
  · rw [conj_sq A P hP, h, mul_zero, zero_mul]
  · rw [conj_sq A P hP, h]
  · rw [conj_sq A P hP, h, mul_one,
      Matrix.nonsing_inv_mul P ((Matrix.isUnit_iff_isUnit_det P).1 hP)]
  · simp [shift]
  · ext i; fin_cases i <;> simp
  · ext i; fin_cases i <;> simp
  · ext i; fin_cases i <;> simp
  · ext i; fin_cases i <;> simp
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [LinearMap.toMatrix_apply, shift]
  · ext i
    fin_cases i <;>
      norm_num [mirror, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · ext i
    fin_cases i <;>
      norm_num [mirror, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

end Arche.Developments.TwoTables.Claim4
