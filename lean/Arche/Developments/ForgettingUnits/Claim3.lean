import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Algebra.GroupWithZero.Associated

set_option autoImplicit false

namespace Arche.Developments.ForgettingUnits.Claim3

/-!
Certificate for the claim `m3` of `dev.ring.factors.associates.forgetting-units`, stated in
"In a domain associates differ by a unit".
-/

/-- In every integral domain, if `a` divides `b` and `b` divides `a`, then `b = u a` with a
unit `u`. The case `a = b = 0` is included. -/
theorem certificate (R : Type*) [CommRing R] [IsDomain R] (a b : R) (hab : a ∣ b) (hba : b ∣ a) :
    ∃ u : R, IsUnit u ∧ b = u * a := by
  obtain ⟨s, rfl⟩ := hab
  obtain ⟨t, ht⟩ := hba
  by_cases h : a = 0
  · exact ⟨1, isUnit_one, by simp [h]⟩
  · have h1 : a * (s * t) = a * 1 := by rw [mul_one, ← mul_assoc, ← ht]
    exact ⟨s, IsUnit.of_mul_eq_one t (mul_left_cancel₀ h h1), mul_comm _ _⟩

end Arche.Developments.ForgettingUnits.Claim3
