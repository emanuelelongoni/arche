import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.SeventySevenYears.Claim5

/-!
Certificate for the claim `m5` of `dev.lin.det.clever.seventy-seven-years`, stated in the section
"In the other order".

A matrix made of an upper and a lower part is `fromRows U L`, one made of a left and a right part is
`fromCols P Q`, and one made of four blocks is `fromBlocks`. The two sizes may be 0.
-/

open Matrix

/-- The upper `m` rows of the matrix with four blocks. -/
def upper {R m n : Type*} [CommRing R] [DecidableEq m] (A : Matrix m n R) :
    Matrix m (m ⊕ n) R := fromCols 1 (-A)

/-- The lower `n` rows of the matrix with four blocks. -/
def lower {R m n : Type*} [CommRing R] [DecidableEq n] (B : Matrix n m R) :
    Matrix n (m ⊕ n) R := fromCols B 1

/-- The claim `m5`. -/
theorem certificate :
    -- 2 on the diagonal and 1 elsewhere, size 20
    (Matrix.of fun i j : Fin 20 => if i = j then (2 : ℤ) else 1).det = 21 ∧
    ∀ (R : Type*) [CommRing R] (m n : ℕ) (A : Matrix (Fin m) (Fin n) R)
      (B : Matrix (Fin n) (Fin m) R),
      -- the matrix `M`
      fromRows (upper A) (lower B) = fromBlocks 1 (-A) B 1 ∧
      -- subtract `B` times the upper rows from the lower ones
      fromRows (upper A) (lower B - B * upper A) = fromBlocks 1 (-A) 0 (1 + B * A) ∧
      -- add `A` times the lower rows to the upper ones
      fromRows (upper A + A * lower B) (lower B) = fromBlocks (1 + A * B) 0 B 1 ∧
      -- the determinant of `M` in two ways
      (fromBlocks 1 (-A) B 1).det = (1 + B * A).det ∧
      (fromBlocks 1 (-A) B 1).det = (1 + A * B).det := by
  refine ⟨?_, fun R _ m n A B => ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · have h : (Matrix.of fun i j : Fin 20 => if i = j then (2 : ℤ) else 1) =
        1 + (Matrix.of fun (_ : Fin 20) (_ : Fin 1) => (1 : ℤ)) *
          (Matrix.of fun (_ : Fin 1) (_ : Fin 20) => (1 : ℤ)) := by
      ext i j
      by_cases hij : i = j <;> simp [Matrix.mul_apply, hij]
    rw [h, det_one_add_mul_comm]
    simp [Matrix.mul_apply]
  · exact fromRows_fromCols_eq_fromBlocks _ _ _ _
  · ext (i | i) (j | j) <;> simp [upper, lower, mul_fromCols]
  · ext (i | i) (j | j) <;> simp [upper, lower, mul_fromCols]
  · rw [det_fromBlocks_one₁₁, Matrix.mul_neg, sub_neg_eq_add]
  · rw [det_fromBlocks_one₂₂, Matrix.neg_mul, sub_neg_eq_add]

end Arche.Developments.SeventySevenYears.Claim5
