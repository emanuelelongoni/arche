import Arche.Lessons.Next.N1Cancel.FiniteRings
import Mathlib.Algebra.Field.IsField

set_option autoImplicit false

namespace Arche.Developments.NineAtMost.Claim4

/-!
Certificate for the claim `m4` of `dev.ring.cancel.few-divisors.nine-at-most`, stated in the section
"What can be cancelled can be inverted". It uses the certificate of the proof atom
`ring.cancel.finite-sides.proof`.
-/

open Arche.Lessons.Next.N1Cancel.FiniteRings

/-- The claim `m4`. -/
theorem certificate :
    -- in a finite ring, commutative or not, each `a ≠ 0` is a unit or a zero divisor on both sides,
    -- and no unit is a zero divisor on any side
    (∀ (R : Type*) [Ring R] [Finite R] (a : R), a ≠ 0 →
      (IsUnit a ∨ (IsLeftZeroDivisor a ∧ IsRightZeroDivisor a)) ∧
      ¬ (IsUnit a ∧ (IsLeftZeroDivisor a ∨ IsRightZeroDivisor a))) ∧
    -- in a finite ring `a b = 1` implies `b a = 1`
    (∀ (R : Type*) [Ring R] [Finite R] (a b : R), a * b = 1 → b * a = 1) ∧
    -- a finite commutative ring with `1 ≠ 0` and without zero divisors is a field
    (∀ (R : Type*) [CommRing R] [Finite R], (1 : R) ≠ 0 → (∀ a : R, ¬ IsLeftZeroDivisor a) →
      IsField R) ∧
    -- the integer `2` is neither a unit nor a zero divisor
    (¬ IsUnit (2 : ℤ) ∧ ¬ IsLeftZeroDivisor (2 : ℤ) ∧ ¬ IsRightZeroDivisor (2 : ℤ)) := by
  refine ⟨fun R _ _ a ha => ⟨?_, ((finite_sides R).1 a ha).2⟩,
    fun R _ _ => (finite_sides R).2, fun R _ _ h1 h => ?_, ?_, ?_, ?_⟩
  · exact ((finite_sides R).1 a ha).1.imp_right fun h => ⟨⟨ha, h.1⟩, ha, h.2⟩
  · exact ⟨⟨1, 0, h1⟩, mul_comm, fun {a} ha => (unit_of_not_left ha (h a)).exists_right_inv⟩
  · intro h
    obtain ⟨x, hx⟩ := h.exists_right_inv
    omega
  · rintro ⟨-, x, hx, h⟩
    omega
  · rintro ⟨-, x, hx, h⟩
    omega

end Arche.Developments.NineAtMost.Claim4
