import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.SeventySevenYears.Claim2

/-!
Certificate for the claim `m2` of `dev.lin.det.clever.seventy-seven-years`, stated in the example of the section
"Make zeros".

The rows and columns are numbered 0, 1, 2. `Matrix.updateRow M i r` is `M` with `r` in the place of
row `i`. The entries are read in any commutative ring.
-/

open Matrix

/-- The matrix of the example. -/
def M₀ (R : Type*) [CommRing R] : Matrix (Fin 3) (Fin 3) R := !![1, 2, 1; 2, 5, 4; 3, 8, 10]

/-- The matrix with zeros in the first column. -/
def M₁ (R : Type*) [CommRing R] : Matrix (Fin 3) (Fin 3) R := !![1, 2, 1; 0, 1, 2; 0, 2, 7]

/-- The triangular matrix. -/
def M₂ (R : Type*) [CommRing R] : Matrix (Fin 3) (Fin 3) R := !![1, 2, 1; 0, 1, 2; 0, 0, 3]

/-- The claim `m2`. -/
theorem certificate (R : Type*) [CommRing R] :
    -- subtract the first row twice from the second and three times from the third
    ((M₀ R).updateRow 1 (M₀ R 1 + (-2 : R) • M₀ R 0)).updateRow 2 (M₀ R 2 + (-3 : R) • M₀ R 0)
      = M₁ R ∧
    -- subtract the second row twice from the third
    (M₁ R).updateRow 2 (M₁ R 2 + (-2 : R) • M₁ R 1) = M₂ R ∧
    -- the determinants
    (M₀ R).det = 3 ∧ (M₁ R).det = 3 ∧ (M₂ R).det = 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [M₀, M₁, updateRow_apply] <;> ring
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [M₁, M₂, updateRow_apply]
    ring
  · simp [M₀, det_fin_three]
    ring
  · simp [M₁, det_fin_three]
    ring
  · simp [M₂, det_fin_three]

end Arche.Developments.SeventySevenYears.Claim2
