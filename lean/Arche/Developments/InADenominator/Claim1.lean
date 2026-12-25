import Arche.Lessons.First.W6Points.Six
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.InADenominator.Claim1

/-!
Certificate for the claim `m1` of `dev.ring.points.fractions.in-a-denominator`, stated in the opening.
-/

open Arche.Lessons.First.W6Points

/-- If `3` gets an inverse, then `2` becomes `0`. -/
theorem two_dies {T : Type*} [CommRing T] (f : ZMod 6 →+* T) (h : IsUnit (f 3)) : f 2 = 0 := by
  refine h.mul_right_eq_zero.1 ?_
  rw [← map_mul, show (3 : ZMod 6) * 2 = 0 by decide, map_zero]

/-- The claim `m1`. -/
theorem certificate :
    (¬ ∃ h : ZMod 6, 2 * h = 1) ∧
    (∀ (T : Type*) [CommRing T] (f : ZMod 6 →+* T),
      (IsUnit (f 2) → f 3 = 0) ∧ (IsUnit (f 3) → f 2 = 0)) ∧
    (2 : ZMod 3) * 2 = 1 ∧
    ∀ (T : Type*) [Ring T], IsUnit (0 : T) → (1 : T) = 0 := by
  refine ⟨by decide, fun T _ f => ⟨Six.three_dies f, two_dies f⟩, by decide, fun T _ h => ?_⟩
  exact (isUnit_zero_iff.1 h).symm

end Arche.Developments.InADenominator.Claim1
