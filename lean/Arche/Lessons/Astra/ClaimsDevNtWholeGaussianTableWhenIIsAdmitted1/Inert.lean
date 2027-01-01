import Mathlib.NumberTheory.LegendreSymbol.Basic

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevNtWholeGaussianTableWhenIIsAdmitted1.Inert

/-- A nonzero coordinate would turn the ratio of the two coordinates
into a square root of -1 modulo p. -/
theorem certificate (p : ℕ) (hp : p.Prime) (h3 : p % 4 = 3)
    (x y : ℤ) (h : (p : ℤ) ∣ x ^ 2 + y ^ 2) :
    (p : ℤ) ∣ x ∧ (p : ℤ) ∣ y := by
  let : Fact p.Prime := ⟨hp⟩
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h
  rw [Int.cast_add, Int.cast_pow, Int.cast_pow] at hz
  have he := eq_neg_of_add_eq_zero_left hz
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · by_contra hx
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq hx he h3
  · by_contra hy
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq' hy he h3

end Arche.Lessons.Astra.ClaimsDevNtWholeGaussianTableWhenIIsAdmitted1.Inert
