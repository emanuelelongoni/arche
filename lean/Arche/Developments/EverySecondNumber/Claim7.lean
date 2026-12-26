import Arche.Lessons.QuadraticForms.TwoAdic

set_option autoImplicit false

namespace Arche.Developments.EverySecondNumber.Claim7

open Arche.Lessons.QuadraticForms Shared

/-!
Certificate for the claim `m7` of `dev.nt.quadratic.formulas.every-second-number`, stated in the
section "The numbers that can be reached" for the prime two.
-/

/-- In the 2-adic numbers `x ^ 2 + y ^ 2 + z ^ 2 = 0` has only the solution zero. -/
theorem three_squares {x y z : ℚ_[2]} (h : x ^ 2 + y ^ 2 + z ^ 2 = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  have m : TwoAdic.r (-1) = 7 := by rw [TwoAdic.r, map_neg, map_one]; decide
  have k : hilb (((-1 : ℤ_[2]) : ℚ_[2])) ((-1 : ℤ_[2]) : ℚ_[2]) = -1 :=
    TwoAdic.three (.inr m) (.inr m)
  rw [hilb_neg] at k
  by_contra hne
  exact k ⟨x, y, z, by simpa using hne, by push_cast; linear_combination h⟩

/-- The claim `m7`. -/
theorem certificate :
    (∃ x y : ℚ_[2], 2 = x ^ 2 + y ^ 2) ∧
    (∃ x y : ℚ_[2], 5 = x ^ 2 + y ^ 2) ∧
    (¬ ∃ x y : ℚ_[2], -1 = x ^ 2 + y ^ 2) ∧
    (∀ x y z : ℚ_[2], x ^ 2 + y ^ 2 + z ^ 2 = 0 ↔ x = 0 ∧ y = 0 ∧ z = 0) := by
  refine ⟨⟨1, 1, by norm_num⟩, ⟨2, 1, by norm_num⟩, ?_, fun x y z => ⟨three_squares, ?_⟩⟩
  · rintro ⟨x, y, h⟩
    exact one_ne_zero (three_squares (x := x) (y := y) (z := 1) (by linear_combination -h)).2.2
  · rintro ⟨rfl, rfl, rfl⟩; norm_num

end Arche.Developments.EverySecondNumber.Claim7
