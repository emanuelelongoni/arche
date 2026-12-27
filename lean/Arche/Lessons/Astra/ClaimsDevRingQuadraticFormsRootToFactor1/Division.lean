import Mathlib.NumberTheory.Zsqrtd.Basic

namespace Arche.Lessons.Astra.ClaimsDevRingQuadraticFormsRootToFactor1.Division

abbrev R := Zsqrtd (-2)
def s : R := ⟨0,1⟩

theorem divisions :
    s^2 = -2 ∧
    (55:ℤ)^2 + 2 = 3 * 1009 ∧
    (1009:R) = 18*(55+s) + (19-18*s) ∧
    55+s = (1+s)*(19-18*s) ∧
    (1009:ℤ) = 19^2 + 2*18^2 := by decide

end Arche.Lessons.Astra.ClaimsDevRingQuadraticFormsRootToFactor1.Division
