import Mathlib

namespace Arche.Lessons.Astra.ClaimsReciprocity1.Columns

theorem period (a p q : ℕ) (hp : Odd p) (hq : Odd q)
    (h : p % (4*a) = q % (4*a)) : jacobiSym a p = jacobiSym a q := by
  rw [jacobiSym.mod_right' a hp, jacobiSym.mod_right' a hq, h]

theorem certificate (a : ℕ) (_ha : 1 ≤ a) (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hpa : ¬ p ∣ 2*a) (hqa : ¬ q ∣ 2*a) (h : p % (4*a) = q % (4*a)) :
    IsSquare (a : ZMod p) ↔ IsSquare (a : ZMod q) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact q.Prime := ⟨hq⟩
  have po := hp.odd_of_ne_two (by rintro rfl; exact hpa (dvd_mul_right ..))
  have qo := hq.odd_of_ne_two (by rintro rfl; exact hqa (dvd_mul_right ..))
  apply not_iff_not.mp
  have H : ¬ IsSquare ((a : ℤ) : ZMod p) ↔ ¬ IsSquare ((a : ℤ) : ZMod q) := by
    rw [← ZMod.nonsquare_iff_jacobiSym_eq_neg_one, ← ZMod.nonsquare_iff_jacobiSym_eq_neg_one,
      period a p q po qo h]
  simpa only [Int.cast_natCast] using H

end Arche.Lessons.Astra.ClaimsReciprocity1.Columns
