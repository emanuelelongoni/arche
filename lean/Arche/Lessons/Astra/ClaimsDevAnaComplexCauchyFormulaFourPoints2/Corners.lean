import Mathlib
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaComplexCauchyFormulaFourPoints2.Corners
open Complex Polynomial Finset

def cubic (a b c d z : ℂ) := a + b*z + c*z^2 + d*z^3

theorem four_values (a b c d : ℂ)
    (h₁ : cubic a b c d 1 = 2) (h₂ : cubic a b c d I = 4)
    (h₃ : cubic a b c d (-1) = 6) (h₄ : cubic a b c d (-I) = 8) :
    a = 5 ∧ c = -1 := by
  unfold cubic at *
  rw [I_sq] at h₂
  rw [neg_sq, I_sq] at h₄
  constructor
  · linear_combination (h₁ + h₂ + h₃ + h₄) / 4
  · linear_combination (h₁ - h₂ + h₃ - h₄) / 4

end Arche.Lessons.Astra.ClaimsDevAnaComplexCauchyFormulaFourPoints2.Corners
