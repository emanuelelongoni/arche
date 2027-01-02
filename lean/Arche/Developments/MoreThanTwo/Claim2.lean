import Mathlib.Data.ZMod.Basic

set_option autoImplicit false

namespace Arche.Developments.MoreThanTwo.Claim2

/-!
Certificate for the claim `m2` of `dev.ring.cancel.square-roots.more-than-two`, stated in the
section "To cancel, and to divide".
-/

/-- The claim `m2`. -/
theorem certificate :
    -- an inverse on the left is enough to cancel on the left
    (∀ (R : Type*) [Ring R] (a b : R), b * a = 1 → Function.Injective fun x : R => a * x) ∧
    -- among the integers `2` can be cancelled and is not a unit
    (Function.Injective fun x : ℤ => 2 * x) ∧ ¬ IsUnit (2 : ℤ) ∧
    -- on the clock with eight hours
    (3 * 3 : ZMod 8) = 1 ∧ (2 * 4 : ZMod 8) = 0 := by
  refine ⟨fun R _ a b h x y hxy => ?_, fun x y hxy => ?_, ?_, by decide, by decide⟩
  · have h' : a * x = a * y := hxy
    calc x = b * (a * x) := by rw [← mul_assoc, h, one_mul]
      _ = y := by rw [h', ← mul_assoc, h, one_mul]
  · have h' : 2 * x = 2 * y := hxy
    omega
  · rw [Int.isUnit_iff]
    omega

end Arche.Developments.MoreThanTwo.Claim2
