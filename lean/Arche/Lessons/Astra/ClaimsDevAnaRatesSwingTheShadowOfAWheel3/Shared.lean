
import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevAnaRatesSwingTheShadowOfAWheel3.Shared

open Real Set MeasureTheory
noncomputable section

def V (x : ℝ) := x^4 - x^6
def f (A x : ℝ) := √(1 / (2 * (V A - V x)))
def Good (A : ℝ) := 0 < A ∧ A < √(2/3)
def solution (A : ℝ) (x v : ℝ → ℝ) := x 0 = A ∧ v 0 = 0 ∧
  (∀ t, HasDerivAt x (v t) t) ∧ (∀ t, HasDerivAt v (-deriv V (x t)) t)
def Released (A T : ℝ) := ∃ x v, solution A x v ∧ range x = Icc (-A) A ∧
  IsLeast {P | 0 < P ∧ Function.Periodic x P} T ∧
  ∀ y u, solution A y u → y = x ∧ u = v

def K (A t : ℝ) := A^2 * (1+t^2 - A^2*(1+t^2+t^4))
def g (A t : ℝ) := √(1 / (2 * (1-t^2) * K A t))
def period (A : ℝ) := 2 * ∫ t in (-1:ℝ)..1, g A t

end

end Arche.Lessons.Astra.ClaimsDevAnaRatesSwingTheShadowOfAWheel3.Shared
