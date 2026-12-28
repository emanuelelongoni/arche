import Arche.Lessons.Padic.Squares

set_option autoImplicit false

namespace Arche.Developments.WhatWillLast.Claim6

open Arche.Lessons.Padic

/-!
Certificate for the claim `m6` of `dev.nt.padic.hensel.what-will-last`, stated in the section
"Which numbers are squares?".

An ordered field is a field with a linear order that respects sums and products
(`IsStrictOrderedRing`).
-/

/-- `-7 = 1 - 8` is a square in `ℚ_2`. -/
theorem minus_seven : IsSquare (-7 : ℚ_[2]) := by
  have hu : IsUnit (-7 : ℤ_[2]) := (Squares.unitRed _).mpr (by
    rw [map_neg, map_ofNat]; exact (by decide : (-7 : ZMod 2) ≠ 0))
  have hs := (Squares.integralSquare _ hu).mpr ((Squares.two _ hu).mpr ⟨-1, by ring⟩)
  rwa [show ((-7 : ℤ_[2]) : ℚ_[2]) = -7 from rfl] at hs

/-- For an odd prime `p` the number `1 - p` has the last digit 1 and is a square in `ℚ_p`. -/
theorem one_sub {p : ℕ} [Fact p.Prime] (h : p ≠ 2) : IsSquare (1 - p : ℚ_[p]) := by
  have rem : PadicInt.toZMod (1 - (p : ℤ_[p])) = 1 := by simp
  have hu := (Squares.unitRed _).mpr (rem.trans_ne one_ne_zero)
  have hs := (Squares.odd h _ hu).mpr (by rw [rem]; exact ⟨1, by simp⟩)
  simpa using (Squares.integralSquare _ hu).mpr hs

/-- In an ordered field squares are not negative, so `ℚ_p` is not one. -/
theorem no_order (p : ℕ) [hp : Fact p.Prime] (o : LinearOrder ℚ_[p]) :
    ¬ IsStrictOrderedRing ℚ_[p] := by
  intro ho
  by_cases h : p = 2
  · subst h
    have h7 : (0 : ℚ_[2]) < 7 := by norm_num
    exact (neg_lt_zero.mpr h7).not_ge minus_seven.nonneg
  · have h1 : (1 : ℚ_[p]) < p := by exact_mod_cast hp.out.one_lt
    exact (sub_neg.mpr h1).not_ge (one_sub h).nonneg

/-- The claim `m6`. -/
theorem certificate :
    IsSquare (-7 : ℚ_[2]) ∧
    (∀ (p : ℕ) [Fact p.Prime], Odd p → IsSquare (1 - p : ℚ_[p])) ∧
    -- no linear order makes `ℚ_p` an ordered field
    ∀ (p : ℕ) [Fact p.Prime] (_ : LinearOrder ℚ_[p]), ¬ IsStrictOrderedRing ℚ_[p] :=
  ⟨minus_seven, fun p _ ho => one_sub (by rintro rfl; exact absurd ho (by decide)), no_order⟩

end Arche.Developments.WhatWillLast.Claim6
