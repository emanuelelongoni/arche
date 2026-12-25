import Arche.Lessons.First.W6Polynomials.Universal
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.WhatGoesForX.Claim4

/-!
Certificate for the claim `m4` of `dev.ring.free.universal.what-goes-for-x`, stated in the section "When the letter is not free".
Rings have a `1` and need not be commutative.
The product `(s - c)(s + c)` is not in the claim; the drills of this reading use it.
-/

open Polynomial

/-- The product with an element of any ring. -/
theorem expand {S : Type*} [Ring S] (s c : S) :
    (s - c) * (s + c) = s ^ 2 + s * c - c * s - c ^ 2 := by
  noncomm_ring

/-- The product is the difference of the squares exactly if the two elements commute. -/
theorem expand_iff {S : Type*} [Ring S] (s c : S) :
    (s - c) * (s + c) = s ^ 2 - c ^ 2 ↔ s * c = c * s := by
  have e : (s - c) * (s + c) = s ^ 2 - c ^ 2 + (s * c - c * s) := by rw [expand]; abel
  rw [e, add_eq_left, sub_eq_zero]

/-- The square of a sum in any ring. -/
theorem square {S : Type*} [Ring S] (s c : S) :
    (s + c) ^ 2 = s ^ 2 + s * c + c * s + c ^ 2 := by
  noncomm_ring

/-- The usual formula for the square of a sum holds exactly if the two elements commute. -/
theorem square_iff {S : Type*} [Ring S] (s c : S) :
    (s + c) ^ 2 = s ^ 2 + 2 * c * s + c ^ 2 ↔ s * c = c * s := by
  have e : (s + c) ^ 2 = s ^ 2 + 2 * c * s + c ^ 2 + (s * c - c * s) := by noncomm_ring
  rw [e, add_eq_left, sub_eq_zero]

/-- The claim `m4`. -/
theorem certificate :
    (∀ (R : Type*) [Ring R] (c : R), ((X : R[X]) + C c) ^ 2 = X ^ 2 + 2 * C c * X + C c ^ 2) ∧
    (∀ (S : Type*) [Ring S] (s c : S),
      (s + c) ^ 2 = s ^ 2 + s * c + c * s + c ^ 2 ∧
      ((s + c) ^ 2 = s ^ 2 + 2 * c * s + c ^ 2 ↔ s * c = c * s)) ∧
    (!![1, 0; 0, 0] * !![0, 1; 0, 0] = (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℤ) ∧
      !![0, 1; 0, 0] * !![1, 0; 0, 0] = (0 : Matrix (Fin 2) (Fin 2) ℤ)) ∧
    -- the same over every field
    ∀ (K : Type*) [Field K],
      !![1, 0; 0, 0] * !![0, 1; 0, 0] = (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) K) ∧
      !![0, 1; 0, 0] * !![1, 0; 0, 0] = (0 : Matrix (Fin 2) (Fin 2) K) :=
  ⟨fun _ _ c => (square_iff _ _).2 (X_mul_C c), fun _ _ s c => ⟨square s c, square_iff s c⟩,
    by decide, fun K _ => ⟨Arche.Lessons.First.W6Polynomials.Universal.c_mul_s K,
      Arche.Lessons.First.W6Polynomials.Universal.s_mul_c K⟩⟩

end Arche.Developments.WhatGoesForX.Claim4
