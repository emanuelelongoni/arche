import Arche.Lessons.Places.Quartic

namespace Arche.Lessons.Astra.ClaimsDevNtPlacesQuarticOneSignTooMany1.Rational

open Arche.Lessons.Places.Quartic

/-- Without the symbol (m3). Scale the outer coordinates to a coprime pair.
The integer obstruction uses quadratic reciprocity on the prime factors of the
middle coordinate, then rules out a fourth root of 2 modulo 17. -/
theorem certificate (x y z : ℚ) (h : 2 * y ^ 2 = x ^ 4 - 17 * z ^ 4) :
    (x, y, z) = (0, 0, 0) := by
  by_cases hxz : x = 0 ∧ z = 0
  · obtain ⟨rfl, rfl⟩ := hxz
    have hy : y = 0 := by simpa using h
    rw [hy]
  obtain ⟨t, a, c, _, ha, hc, cop⟩ := coprimeMultiple hxz
  have scaled : 2 * (t ^ 2 * y) ^ 2 = ((a ^ 4 - 17 * c ^ 4 : ℤ) : ℚ) := by
    push_cast
    rw [← ha, ← hc]
    linear_combination t ^ 4 * h
  obtain ⟨b, hb⟩ := integerOfTwice scaled
  rw [hb] at scaled
  exact False.elim (noInteger (y := b) cop (by exact_mod_cast scaled))

end Arche.Lessons.Astra.ClaimsDevNtPlacesQuarticOneSignTooMany1.Rational
