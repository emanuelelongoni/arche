import Mathlib.Algebra.Ring.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing

set_option autoImplicit false

namespace Arche.Developments.AHundredRows.Claim2

/-!
Certificate for the claim `m2` of `dev.ring.cancel.rectangular.a-hundred-rows`, stated in the
section "Two products from two factors", at the atom "From one order to the other".

The ring need not be commutative.
-/

/-- The claim `m2`: each half needs an inverse on its own side only. -/
theorem certificate (R : Type*) [Ring R] (a b u : R) :
    ((1 - a * b) * u = 1 → a * b * u = u - 1 ∧ (1 - b * a) * (1 + b * u * a) = 1) ∧
    (u * (1 - a * b) = 1 → u * a * b = u - 1 ∧ (1 + b * u * a) * (1 - b * a) = 1) := by
  constructor
  · intro h
    have h1 : a * b * u = u - 1 := by
      rw [sub_mul, one_mul] at h
      rw [← h, sub_sub_cancel]
    refine ⟨h1, ?_⟩
    calc (1 - b * a) * (1 + b * u * a) = 1 - b * a + b * u * a - b * (a * b * u) * a := by
          noncomm_ring
      _ = 1 := by rw [h1]; noncomm_ring
  · intro h
    have h1 : u * a * b = u - 1 := by
      rw [mul_sub, mul_one, ← mul_assoc] at h
      rw [← h, sub_sub_cancel]
    refine ⟨h1, ?_⟩
    calc (1 + b * u * a) * (1 - b * a) = 1 - b * a + b * u * a - b * (u * a * b) * a := by
          noncomm_ring
      _ = 1 := by rw [h1]; noncomm_ring

end Arche.Developments.AHundredRows.Claim2
