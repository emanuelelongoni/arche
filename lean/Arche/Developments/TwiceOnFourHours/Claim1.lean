import Arche.Lessons.First.W2Sequences.Ends

set_option autoImplicit false

namespace Arche.Developments.TwiceOnFourHours.Claim1

/-!
Certificate for the claim `m1` of `dev.mod.sequences.ends.twice-on-four-hours`, stated in the opening,
in the guess about twelve hours and in the pause on the clock with eight hours.

`mul n a` is multiplication by `a` on the clock `ℤ/n`. Its range is what arrives, its kernel is what
becomes `0`.
-/

open Arche.Lessons.First.W2Sequences.Ends

/-- The claim `m1`. -/
theorem certificate :
    -- four hours, doubling
    ((LinearMap.range (mul 4 2) : Set (ZMod 4)) = {0, 2} ∧
      (LinearMap.ker (mul 4 2) : Set (ZMod 4)) = {0, 2}) ∧
    -- eight hours, doubling
    ((LinearMap.range (mul 8 2) : Set (ZMod 8)) = {0, 2, 4, 6} ∧
      (LinearMap.ker (mul 8 2) : Set (ZMod 8)) = {0, 4}) ∧
    -- eight hours, multiplication by `4`
    ((LinearMap.range (mul 8 4) : Set (ZMod 8)) = {0, 4} ∧
      (LinearMap.ker (mul 8 4) : Set (ZMod 8)) = {0, 2, 4, 6}) ∧
    -- twelve hours: what arrives under `3` is what dies under `4` and what dies under `8`
    ((LinearMap.range (mul 12 3) : Set (ZMod 12)) = {0, 3, 6, 9} ∧
      LinearMap.range (mul 12 3) = LinearMap.ker (mul 12 4) ∧
      LinearMap.range (mul 12 3) = LinearMap.ker (mul 12 8)) := by
  have r : (LinearMap.range (mul 12 3) : Set (ZMod 12)) = {0, 3, 6, 9} :=
    range_eq_of _ _ (by decide)
  have k4 : (LinearMap.ker (mul 12 4) : Set (ZMod 12)) = {0, 3, 6, 9} := ker_eq_of _ _ (by decide)
  have k8 : (LinearMap.ker (mul 12 8) : Set (ZMod 12)) = {0, 3, 6, 9} := ker_eq_of _ _ (by decide)
  exact ⟨⟨range_eq_of _ _ (by decide), ker_eq_of _ _ (by decide)⟩,
    ⟨range_eq_of _ _ (by decide), ker_eq_of _ _ (by decide)⟩,
    ⟨range_eq_of _ _ (by decide), ker_eq_of _ _ (by decide)⟩,
    r, SetLike.coe_injective (r.trans k4.symm), SetLike.coe_injective (r.trans k8.symm)⟩

end Arche.Developments.TwiceOnFourHours.Claim1
