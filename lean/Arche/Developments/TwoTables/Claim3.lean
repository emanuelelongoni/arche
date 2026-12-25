import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

set_option autoImplicit false

namespace Arche.Developments.TwoTables.Claim3

open Matrix Real

/-!
Certificate for the claim `m3` of `dev.lin.bases.matrix.two-tables`, stated in the pause on two
turns.
-/

/-- The matrix of the turn by the angle `a`. -/
noncomputable def R (a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![cos a, -sin a; sin a, cos a]

/-- The claim `m3`. -/
theorem certificate (a b : ℝ) :
    -- two turns together are one turn
    R a * R b = R (a + b) ∧
    -- the first column of the product, and the first column of the turn by `a + b`
    (fun i => (R a * R b) i 0) = ![cos a * cos b - sin a * sin b, sin a * cos b + cos a * sin b] ∧
    (fun i => R (a + b) i 0) = ![cos (a + b), sin (a + b)] ∧
    -- so the addition formulas hold
    cos (a + b) = cos a * cos b - sin a * sin b ∧
    sin (a + b) = sin a * cos b + cos a * sin b := by
  refine ⟨?_, ?_, ?_, cos_add a b, sin_add a b⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [R, Matrix.mul_apply, Fin.sum_univ_two, cos_add, sin_add] <;> ring
  · ext i
    fin_cases i
    · simp [R, Matrix.mul_apply, Fin.sum_univ_two]
      ring
    · simp [R, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i
    fin_cases i <;> simp [R]

end Arche.Developments.TwoTables.Claim3
