import Mathlib.Algebra.Field.Rat
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Arche.Developments.LinearSystems.Claim3
open Matrix

/-!
Certificate for the claim `m3` of `dev.lin.systems.how-many-solutions`, stated in the section "Making
the equations simple": the equations `2x + 4y = 6`, `3x + 5y = 8` over the rational numbers and the two
invertible matrices that simplify them.
-/

/-- The matrix that divides the first equation by 2. -/
def half : Matrix (Fin 2) (Fin 2) ℚ := !![1 / 2, 0; 0, 1]
/-- The matrix that subtracts the first equation three times from the second. -/
def subtract : Matrix (Fin 2) (Fin 2) ℚ := !![1, 0; -3, 1]

/-- The claim `m3`. -/
theorem certificate :
    -- exactly one solution
    (∀ x y : ℚ, (2 * x + 4 * y = 6 ∧ 3 * x + 5 * y = 8) ↔ (x = 1 ∧ y = 1)) ∧
    -- the two matrices
    half = !![1 / 2, 0; 0, 1] ∧ subtract = !![1, 0; -3, 1] ∧
    -- the first divides the first equation by 2, whatever the two equations are
    (∀ (n : ℕ) (A : Matrix (Fin 2) (Fin n) ℚ) (b : Fin 2 → ℚ),
      (∀ j, (half * A) 0 j = A 0 j / 2 ∧ (half * A) 1 j = A 1 j) ∧
        half *ᵥ b = ![b 0 / 2, b 1]) ∧
    -- the second subtracts the first equation three times from the second
    (∀ (n : ℕ) (A : Matrix (Fin 2) (Fin n) ℚ) (b : Fin 2 → ℚ),
      (∀ j, (subtract * A) 0 j = A 0 j ∧ (subtract * A) 1 j = A 1 j - 3 * A 0 j) ∧
        subtract *ᵥ b = ![b 0, b 1 - 3 * b 0]) ∧
    -- the given equations, and what the matrices make of them, one after the other
    (∀ x y : ℚ, !![2, 4; 3, 5] *ᵥ ![x, y] = ![6, 8] ↔
      (2 * x + 4 * y = 6 ∧ 3 * x + 5 * y = 8)) ∧
    half * !![2, 4; 3, 5] = !![1, 2; 3, 5] ∧ half *ᵥ ![6, 8] = ![3, 8] ∧
    subtract * !![1, 2; 3, 5] = !![1, 2; 0, -1] ∧ subtract *ᵥ ![3, 8] = ![3, -1] ∧
    (∀ x y : ℚ, !![1, 2; 0, -1] *ᵥ ![x, y] = ![3, -1] ↔ (x + 2 * y = 3 ∧ -y = -1)) ∧
    -- both matrices are invertible
    IsUnit half ∧ IsUnit subtract := by
  have first (n : ℕ) (A : Matrix (Fin 2) (Fin n) ℚ) (b : Fin 2 → ℚ) :
      (∀ j, (half * A) 0 j = A 0 j / 2 ∧ (half * A) 1 j = A 1 j) ∧
        half *ᵥ b = ![b 0 / 2, b 1] := by
    refine ⟨fun j => ⟨?_, ?_⟩, ?_⟩
    · simp only [half, Matrix.mul_apply, Fin.sum_univ_two, of_apply, cons_val_zero, cons_val_one]
      ring
    · simp only [half, Matrix.mul_apply, Fin.sum_univ_two, of_apply, cons_val_zero, cons_val_one]
      ring
    · ext i
      fin_cases i <;> simp [half, dotProduct, Fin.sum_univ_two]
      ring
  have second (n : ℕ) (A : Matrix (Fin 2) (Fin n) ℚ) (b : Fin 2 → ℚ) :
      (∀ j, (subtract * A) 0 j = A 0 j ∧ (subtract * A) 1 j = A 1 j - 3 * A 0 j) ∧
        subtract *ᵥ b = ![b 0, b 1 - 3 * b 0] := by
    refine ⟨fun j => ⟨?_, ?_⟩, ?_⟩
    · simp only [subtract, Matrix.mul_apply, Fin.sum_univ_two, of_apply, cons_val_zero,
        cons_val_one]
      ring
    · simp only [subtract, Matrix.mul_apply, Fin.sum_univ_two, of_apply, cons_val_zero,
        cons_val_one]
      ring
    · ext i
      fin_cases i <;> simp [subtract, dotProduct, Fin.sum_univ_two]
      ring
  refine ⟨fun x y => ⟨fun ⟨h1, h2⟩ => ?_, ?_⟩, rfl, rfl, first, second, fun x y => ?_, ?_,
    ?_, ?_, ?_, fun x y => ?_, ?_, ?_⟩
  · -- divide by 2, then subtract three times
    have h3 : x + 2 * y = 3 := by linear_combination (1 / 2) * h1
    have h4 : -y = -1 := by linear_combination h2 - 3 * h3
    have hy : y = 1 := neg_injective h4
    exact ⟨by linear_combination h3 - 2 * hy, hy⟩
  · rintro ⟨rfl, rfl⟩
    norm_num
  · simp [funext_iff, Fin.forall_fin_two, mul_comm]
  · ext i j
    fin_cases i
    · refine ((first 2 _ 0).1 j).1.trans ?_
      fin_cases j <;> norm_num
    · exact ((first 2 _ 0).1 j).2
  · rw [(first 0 0 _).2]
    norm_num
  · ext i j
    fin_cases i
    · exact ((second 2 _ 0).1 j).1
    · refine ((second 2 _ 0).1 j).2.trans ?_
      fin_cases j <;> norm_num
  · rw [(second 0 0 _).2]
    norm_num
  · have e : !![1, 2; 0, -1] *ᵥ ![x, y] = ![x + 2 * y, -y] := by
      ext i
      fin_cases i <;> simp [mul_comm]
    rw [e]
    constructor
    · exact fun h => ⟨congrFun h 0, congrFun h 1⟩
    · rintro ⟨h, k⟩
      rw [h, k]
  · rw [Matrix.isUnit_iff_isUnit_det, half, Matrix.det_fin_two_of]
    norm_num
  · rw [Matrix.isUnit_iff_isUnit_det, subtract, Matrix.det_fin_two_of]
    norm_num

end Arche.Developments.LinearSystems.Claim3
