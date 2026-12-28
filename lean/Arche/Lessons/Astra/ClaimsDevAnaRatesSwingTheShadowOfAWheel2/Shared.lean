import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevAnaRatesSwingTheShadowOfAWheel2.Shared
def Motion (V : ℝ → ℝ) (a h : ℝ) (x : ℝ → ℝ) : Prop :=
  x 0 = a + h ∧ deriv x 0 = 0 ∧ ∀ t, HasDerivAt x (deriv x t) t ∧
    HasDerivAt (deriv x) (-deriv V (x t)) t
def Least (x : ℝ → ℝ) (T : ℝ) : Prop :=
  IsLeast {s : ℝ | 0 < s ∧ Function.Periodic x s} T
def Period (V : ℝ → ℝ) (a h T : ℝ) : Prop :=
  ∃ x, Motion V a h x ∧ Least x T
end Arche.Lessons.Astra.ClaimsDevAnaRatesSwingTheShadowOfAWheel2.Shared
