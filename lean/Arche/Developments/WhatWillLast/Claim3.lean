import Arche.Lessons.Padic.Squares

set_option autoImplicit false

namespace Arche.Developments.WhatWillLast.Claim3

open Arche.Lessons.Padic

/-!
Certificate for the claim `m3` of `dev.nt.padic.hensel.what-will-last`, stated in the section
"Small is not enough".
-/

/-- No 3-adic number has the square 3: the exponent of 3 in a square is even. -/
theorem three (b : ℚ_[3]) : b ^ 2 ≠ 3 := by
  intro h
  have e := congrArg Padic.valuation h
  rw [Padic.valuation_pow, show (3 : ℚ_[3]) = ((3 : ℕ) : ℚ_[3]) by norm_num,
    Padic.valuation_p] at e
  omega

/-- No 2-adic number has the square 5: it would be odd, and 5 does not leave the remainder 1
modulo 8. -/
theorem five (b : ℚ_[2]) : b ^ 2 ≠ 5 := by
  intro h
  have hu : IsUnit (5 : ℤ_[2]) := (Squares.unitRed _).mpr (by
    rw [map_ofNat]; exact (by decide : (5 : ZMod 2) ≠ 0))
  have hs : IsSquare ((5 : ℤ_[2]) : ℚ_[2]) := ⟨b, by rw [← sq, h]; rfl⟩
  have hd := map_dvd (PadicInt.toZModPow 3)
    ((Squares.two _ hu).mp ((Squares.integralSquare _ hu).mp hs))
  rw [map_ofNat, map_sub, map_one, map_ofNat] at hd
  exact (by decide : ¬ (8 : ZMod (2 ^ 3)) ∣ 5 - 1) hd

/-- The claim `m3`. -/
theorem certificate :
    ((∀ b : ℚ_[3], b ^ 2 ≠ 3) ∧ (0 : ℤ) ^ 2 ≡ 3 [ZMOD 3]) ∧
    ((∀ b : ℚ_[2], b ^ 2 ≠ 5) ∧ (1 : ℤ) ^ 2 ≡ 5 [ZMOD 4]) :=
  ⟨⟨three, by decide⟩, five, by decide⟩

end Arche.Developments.WhatWillLast.Claim3
