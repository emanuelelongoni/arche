import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Notation

set_option autoImplicit false

namespace Arche.Developments.MissedPoints.Claim6

/-!
Certificate for the claim `m6` of `dev.lin.nearest.best.three-points`, stated in the problem
"Which rules does the way back keep?".
-/

open Matrix
open scoped ComplexOrder

variable {K : Type*} [RCLike K] {m n : ℕ}

/-- `X = A⁺`: the four equations. -/
def IsPlus (A : Matrix (Fin m) (Fin n) K) (X : Matrix (Fin n) (Fin m) K) : Prop :=
  A * X * A = A ∧ X * A * X = X ∧ (A * X)ᴴ = A * X ∧ (X * A)ᴴ = X * A

/-- At most one matrix satisfies the four equations, so that one may write `X = A⁺`. -/
theorem unique {A : Matrix (Fin m) (Fin n) K} {X Y : Matrix (Fin n) (Fin m) K}
    (hX : IsPlus A X) (hY : IsPlus A Y) : X = Y := by
  obtain ⟨x1, x2, x3, x4⟩ := hX
  obtain ⟨y1, y2, y3, y4⟩ := hY
  have h1 : A * X = A * Y := by
    calc A * X = (A * X)ᴴ := x3.symm
      _ = (A * Y * (A * X))ᴴ := by rw [← Matrix.mul_assoc, y1]
      _ = A * X * (A * Y) := by rw [conjTranspose_mul, x3, y3]
      _ = A * Y := by rw [← Matrix.mul_assoc, x1]
  have h2 : X * A = Y * A := by
    calc X * A = (X * A)ᴴ := x4.symm
      _ = (X * A * (Y * A))ᴴ := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc A, y1]
      _ = Y * A * (X * A) := by rw [conjTranspose_mul, x4, y4]
      _ = Y * A := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc A, x1]
  calc X = X * A * X := x2.symm
    _ = Y * (A * X) := by rw [h2, Matrix.mul_assoc]
    _ = Y := by rw [h1, ← Matrix.mul_assoc, y2]

/-- If the columns of `A` are independent, `A* A` is invertible and `(A* A)⁻¹ A*` is `A⁺`. -/
theorem of_independent {A : Matrix (Fin m) (Fin n) K}
    (h : LinearIndependent K fun j i => A i j) :
    IsUnit (Aᴴ * A) ∧ IsPlus A ((Aᴴ * A)⁻¹ * Aᴴ) := by
  have hu : IsUnit (Aᴴ * A) :=
    (PosDef.conjTranspose_mul_self A (mulVec_injective_iff.2 h)).isUnit
  have hd := (isUnit_iff_isUnit_det _).1 hu
  have h1 : (Aᴴ * A)⁻¹ * Aᴴ * A = 1 := by rw [Matrix.mul_assoc, nonsing_inv_mul _ hd]
  refine ⟨hu, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.mul_assoc, h1, Matrix.mul_one]
  · rw [h1, Matrix.one_mul]
  · simp [conjTranspose_nonsing_inv, Matrix.mul_assoc]
  · rw [h1, conjTranspose_one]

/-- The row `(1 0)`. -/
def row (K : Type*) [RCLike K] : Matrix (Fin 1) (Fin 2) K := !![1, 0]

/-- The column with the entries `1`, `1`. -/
def col (K : Type*) [RCLike K] : Matrix (Fin 2) (Fin 1) K := !![1; 1]

/-- The claim `m6`. -/
theorem certificate :
    -- at most one matrix is `A⁺`
    (∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) K) (X Y : Matrix (Fin n) (Fin m) K),
      IsPlus A X → IsPlus A Y → X = Y) ∧
    -- independent columns
    (∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) K), (LinearIndependent K fun j i => A i j) →
      IsUnit (Aᴴ * A) ∧ IsPlus A ((Aᴴ * A)⁻¹ * Aᴴ)) ∧
    -- if `X = A⁺` then `A = X⁺` and `X* = (A*)⁺`
    (∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) K) (X : Matrix (Fin n) (Fin m) K),
      IsPlus A X → IsPlus X A ∧ IsPlus Aᴴ Xᴴ) ∧
    -- `A* = A⁺` if and only if `A A* A = A`
    (∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) K), IsPlus A Aᴴ ↔ A * Aᴴ * A = A) ∧
    -- the row `A = (1 0)` and the column `B` with the entries `1`, `1`:
    -- `(AB)⁺ = (1)` and `B⁺ A⁺ = (1/2)`, and these are different
    (∃ (A' : Matrix (Fin 2) (Fin 1) K) (B' : Matrix (Fin 1) (Fin 2) K),
      IsPlus (row K) A' ∧ IsPlus (col K) B' ∧ IsPlus (row K * col K) !![1] ∧
      B' * A' = !![1 / 2] ∧ B' * A' ≠ !![1]) := by
  refine ⟨fun m n A X Y => unique, fun m n A => of_independent, ?_, fun m n A => ⟨And.left, ?_⟩,
    !![1; 0], !![1 / 2, 1 / 2], ?_, ?_, ?_, ?_, ?_⟩
  · rintro m n A X ⟨h1, h2, h3, h4⟩
    refine ⟨⟨h2, h1, h4, h3⟩, ?_, ?_, ?_, ?_⟩
    · rw [← conjTranspose_mul, ← conjTranspose_mul, ← Matrix.mul_assoc, h1]
    · rw [← conjTranspose_mul, ← conjTranspose_mul, ← Matrix.mul_assoc, h2]
    · rw [← conjTranspose_mul, h4, h4]
    · rw [← conjTranspose_mul, h3, h3]
  · intro h
    refine ⟨h, ?_, by simp, by simp⟩
    have h1 := congrArg conjTranspose h
    simpa [Matrix.mul_assoc] using h1
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [row, Matrix.mul_apply]
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [col, Matrix.mul_apply]
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [row, col, Matrix.mul_apply]
  · ext i j
    fin_cases i
    fin_cases j
    simp [Matrix.mul_apply]
  · intro h
    have h1 := congrFun (congrFun h 0) 0
    norm_num [Matrix.mul_apply] at h1

end Arche.Developments.MissedPoints.Claim6
