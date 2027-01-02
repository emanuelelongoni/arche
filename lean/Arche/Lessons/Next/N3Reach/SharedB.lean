import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Tactic

/-! Rational roots of monic cubic and quartic polynomials with integer coefficients. -/

namespace Arche.Lessons.Next.N3Reach.SharedB

open Polynomial

/-- A rational root of `Y³ + aY² + bY + c` is an integer that divides `c`. -/
theorem cubic_root {a b c : ℤ} {y : ℚ} (h : y ^ 3 + a * y ^ 2 + b * y + c = 0) :
    ∃ n : ℤ, y = n ∧ n ∣ c ∧ n ^ 3 + a * n ^ 2 + b * n + c = 0 := by
  obtain ⟨n, hn⟩ : ∃ n : ℤ, algebraMap ℤ ℚ n = y := by
    refine IsIntegrallyClosed.isIntegral_iff.mp
      ⟨X ^ 3 + C a * X ^ 2 + C b * X + C c, by monicity!, ?_⟩
    simp only [eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C]
    exact h
  obtain rfl : y = n := hn.symm
  have h : n ^ 3 + a * n ^ 2 + b * n + c = 0 := by exact_mod_cast h
  exact ⟨n, rfl, ⟨-(n ^ 2 + a * n + b), by linear_combination h⟩, h⟩

/-- A rational root of `X⁴ + aX³ + bX² + cX + d` is an integer that divides `d`. -/
theorem quartic_root {a b c d : ℤ} {y : ℚ} (h : y ^ 4 + a * y ^ 3 + b * y ^ 2 + c * y + d = 0) :
    ∃ n : ℤ, y = n ∧ n ∣ d ∧ n ^ 4 + a * n ^ 3 + b * n ^ 2 + c * n + d = 0 := by
  obtain ⟨n, hn⟩ : ∃ n : ℤ, algebraMap ℤ ℚ n = y := by
    refine IsIntegrallyClosed.isIntegral_iff.mp
      ⟨X ^ 4 + C a * X ^ 3 + C b * X ^ 2 + C c * X + C d, by monicity!, ?_⟩
    simp only [eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C]
    exact h
  obtain rfl : y = n := hn.symm
  have h : n ^ 4 + a * n ^ 3 + b * n ^ 2 + c * n + d = 0 := by exact_mod_cast h
  exact ⟨n, rfl, ⟨-(n ^ 3 + a * n ^ 2 + b * n + c), by linear_combination h⟩, h⟩

end Arche.Lessons.Next.N3Reach.SharedB
