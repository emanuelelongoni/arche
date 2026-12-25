import Arche.Lessons.First.W7Extensions.FourNumbers
import Mathlib.LinearAlgebra.Matrix.ToLin

set_option autoImplicit false

namespace Arche.Developments.RoomToDivide.Claim6

/-!
Certificate for the claim `m6` of `dev.fld.extensions.finite-domain.room-to-divide`, stated in the
problem "Numbers as matrices". Products, commuting and inverses are carried over from the numbers,
as in the solution of the problem.
-/

open Module IntermediateField
open Arche.Lessons.First.W7Extensions

/-- The matrix with the rows `(a, 2b)` and `(b, a)`. -/
def M (a b : ℚ) : Matrix (Fin 2) (Fin 2) ℚ := !![a, 2 * b; b, a]

/-- The set `R` of all these matrices. -/
def R : Set (Matrix (Fin 2) (Fin 2) ℚ) := {A | ∃ a b : ℚ, A = M a b}

/-- The claim `m6`. Here `ℚ⟮√2⟯` is the smallest field that contains `ℚ` and `√2`. -/
theorem certificate :
    -- the field consists of the numbers `a + b√2`
    (∀ x : ℝ, x ∈ ℚ⟮√(2 : ℝ)⟯ ↔ ∃ a b : ℚ, x = a + b * √2) ∧
    -- it has the basis `1, √2`, and in it multiplication by `a + b√2` has the matrix `M a b`
    (∃ B : Basis (Fin 2) ℚ ℚ⟮√(2 : ℝ)⟯, (B 0 : ℝ) = 1 ∧ (B 1 : ℝ) = √2 ∧
      ∀ (a b : ℚ) (x : ℚ⟮√(2 : ℝ)⟯), (x : ℝ) = a + b * √2 →
        LinearMap.toMatrix B B (LinearMap.mulLeft ℚ x) = M a b) ∧
    -- the product of two matrices belongs to the product of the numbers
    (∀ a b a' b' c d : ℚ, ((a : ℝ) + b * √2) * (a' + b' * √2) = c + d * √2 →
      M a b * M a' b' = M c d) ∧
    -- `R` is closed under products, and its elements commute
    (∀ A ∈ R, ∀ A' ∈ R, A * A' ∈ R ∧ A * A' = A' * A) ∧
    -- each element of `R` except 0 has an inverse in `R`
    (∀ A ∈ R, A ≠ 0 → ∃ A' ∈ R, A * A' = 1 ∧ A' * A = 1) ∧
    -- the determinant is `a² - 2b²`, and it is not 0 for rational `a, b` that are not both 0
    (∀ a b : ℚ, (M a b).det = a ^ 2 - 2 * b ^ 2) ∧
    (∀ a b : ℚ, ¬ (a = 0 ∧ b = 0) → a ^ 2 - 2 * b ^ 2 ≠ 0) ∧
    -- the matrix with `a = 0`, `b = 1` has twice the identity as its square
    M 0 1 ^ 2 = (2 : ℚ) • (1 : Matrix (Fin 2) (Fin 2) ℚ) := by
  have sq2 := FourNumbers.sq2
  have mem : ∀ x : ℝ, x ∈ ℚ⟮√(2 : ℝ)⟯ ↔ ∃ a b : ℚ, x = a + b * √2 := fun x => by
    simpa using Quadratic.mem_iff FourNumbers.ns2 FourNumbers.sq2' x
  obtain ⟨B, B0, B1⟩ := FourNumbers.lower
  -- the number with given coordinates
  let num (a b : ℚ) : ℚ⟮√(2 : ℝ)⟯ := ⟨a + b * √2, (mem _).mpr ⟨a, b, rfl⟩⟩
  have num_eq (a b : ℚ) : num a b = a • B 0 + b • B 1 :=
    Subtype.ext (by simp [num, B0, B1, Algebra.smul_def])
  have coord (a b : ℚ) : ∀ i, B.repr (num a b) i = ![a, b] i := by
    intro i
    rw [num_eq]
    fin_cases i <;> simp
  let mat (x : ℚ⟮√(2 : ℝ)⟯) := LinearMap.toMatrix B B (LinearMap.mulLeft ℚ x)
  -- the columns are the images of `1` and `√2`
  have mat_num (a b : ℚ) : mat (num a b) = M a b := by
    have c0 : num a b * B 0 = num a b := Subtype.ext (by simp [B0])
    have c1 : num a b * B 1 = num (2 * b) a := Subtype.ext (by
      simp only [num, MulMemClass.coe_mul, B1]
      push_cast
      linear_combination (b : ℝ) * sq2)
    ext i j
    simp only [mat, LinearMap.toMatrix_apply, LinearMap.mulLeft_apply]
    fin_cases j
    · change B.repr (num a b * B 0) i = _
      rw [c0, coord]
      fin_cases i <;> simp [M]
    · change B.repr (num a b * B 1) i = _
      rw [c1, coord]
      fin_cases i <;> simp [M]
  have mat_mul (x y : ℚ⟮√(2 : ℝ)⟯) : mat x * mat y = mat (x * y) := by
    simp only [mat]
    rw [← LinearMap.toMatrix_comp B B B, LinearMap.mulLeft_mul]
  have mat_one : mat 1 = 1 := by
    simp only [mat]
    rw [LinearMap.mulLeft_one, LinearMap.toMatrix_id]
  have onto (x : ℚ⟮√(2 : ℝ)⟯) : ∃ a b : ℚ, x = num a b := by
    obtain ⟨a, b, h⟩ := (mem x).mp x.2
    exact ⟨a, b, Subtype.ext h⟩
  have mat_mem (x : ℚ⟮√(2 : ℝ)⟯) : mat x ∈ R := by
    obtain ⟨a, b, rfl⟩ := onto x
    exact ⟨a, b, mat_num a b⟩
  have inverse : ∀ A ∈ R, A ≠ 0 → ∃ A' ∈ R, A * A' = 1 ∧ A' * A = 1 := by
    rintro _ ⟨a, b, rfl⟩ h0
    have hx : num a b ≠ 0 := by
      intro h
      refine h0 ?_
      rw [← mat_num, h]
      simp [mat]
    refine ⟨mat (num a b)⁻¹, mat_mem _, ?_, ?_⟩
    · rw [← mat_num, mat_mul, mul_inv_cancel₀ hx, mat_one]
    · rw [← mat_num, mat_mul, inv_mul_cancel₀ hx, mat_one]
  have det (a b : ℚ) : (M a b).det = a ^ 2 - 2 * b ^ 2 := by
    rw [M, Matrix.det_fin_two_of]
    ring
  refine ⟨mem, ⟨B, B0, B1, ?_⟩, ?_, ?_, inverse, det, ?_, ?_⟩
  · intro a b x hx
    rw [show x = num a b from Subtype.ext hx]
    exact mat_num a b
  · intro a b a' b' c d h
    rw [← mat_num, ← mat_num, mat_mul, ← mat_num]
    exact congrArg mat (Subtype.ext h)
  · rintro _ ⟨a, b, rfl⟩ _ ⟨a', b', rfl⟩
    rw [← mat_num, ← mat_num, mat_mul, mat_mul]
    exact ⟨mat_mem _, by rw [mul_comm]⟩
  · intro a b h h0
    obtain ⟨A', -, h1, -⟩ := inverse (M a b) ⟨a, b, rfl⟩ fun e => h
      ⟨by simpa [M] using congrFun (congrFun e 0) 0, by simpa [M] using congrFun (congrFun e 1) 0⟩
    have := congrArg Matrix.det h1
    rw [Matrix.det_mul, det, h0, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [M, pow_two, Matrix.mul_apply, Fin.sum_univ_two]

end Arche.Developments.RoomToDivide.Claim6
