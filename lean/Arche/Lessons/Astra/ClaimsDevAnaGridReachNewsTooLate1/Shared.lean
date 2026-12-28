import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaGridReachNewsTooLate1.Shared

def D : ℤ := 2 * 10^40
def initial (c : ℕ → ℤ) (n : ℕ) (j : ℤ) : ℤ :=
  if 5*j.natAbs < 2*n then 10^40 + c (160*j.natAbs/n) else 0

noncomputable def hump (x : ℝ) : ℝ :=
  if |x| < 0.2 then Real.cos (Real.pi * x / 0.4)^2 else 0

noncomputable def mesh (n : ℕ) (j : ℤ) := (j : ℝ)/(2*n)

def casesN (n : ℕ) : Prop := n = 10 ∨ n = 20 ∨ n = 40 ∨ n = 80 ∨ n = 160

end Arche.Lessons.Astra.ClaimsDevAnaGridReachNewsTooLate1.Shared
