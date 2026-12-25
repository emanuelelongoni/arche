import Arche.Lessons.First.W6Polynomials.Universal
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.WhatGoesForX.Claim5

/-!
Certificate for the claim `m5` of `dev.ring.free.universal.what-goes-for-x`, stated in the pause of the section "Nothing else to say about X".
Rings have a `1` and need not be commutative.
-/

open Polynomial
open Arche.Lessons.First.W6Polynomials

/-- `X + 1` commutes with the constants. -/
theorem plus {R : Type*} [Ring R] (a : R) : (X + 1) * C a = C a * (X + 1) := by
  rw [add_mul, mul_add, X_mul_C, one_mul, mul_one]

/-- The claim `m5`. -/
theorem certificate :
    -- `X + 1` commutes with the constants, and it can do what `X` can do
    (∀ (R : Type*) [Ring R] (a : R), (X + 1) * C a = C a * (X + 1)) ∧
    (∀ (R S : Type*) [Ring R] [Ring S] (φ : R →+* S) (s : S), (∀ a, s * φ a = φ a * s) →
      ∃! F : R[X] →+* S, (∀ a, F (C a) = φ a) ∧ F (X + 1) = s) ∧
    ∀ (R : Type*) [Ring R], ∃ θ : R[X] ≃+* R[X], (∀ a, θ (C a) = C a) ∧ θ X = X + 1 := by
  refine ⟨fun _ _ => plus, fun R S _ _ φ s hs => ?_, fun R _ => ?_⟩
  · have h : ∀ a, (s - 1) * φ a = φ a * (s - 1) := fun a => by
      rw [sub_mul, mul_sub, hs, one_mul, mul_one]
    refine ⟨Universal.hom φ (s - 1) h, ⟨Universal.hom_C φ _ h, ?_⟩, fun G hG => ?_⟩
    · rw [map_add, map_one, Universal.hom_X, sub_add_cancel]
    · refine Universal.unique (fun a => (hG.1 a).trans (Universal.hom_C φ _ h a).symm) ?_
      rw [Universal.hom_X, ← hG.2, map_add, map_one, add_sub_cancel_right]
  · have minus : ∀ a : R, (X - 1) * C a = C a * (X - 1) := fun a => by
      rw [sub_mul, mul_sub, X_mul_C, one_mul, mul_one]
    refine ⟨RingEquiv.ofRingHom (Universal.hom C (X + 1) plus) (Universal.hom C (X - 1) minus)
      (Universal.unique (fun a => ?_) ?_) (Universal.unique (fun a => ?_) ?_),
      Universal.hom_C _ _ plus, Universal.hom_X _ _ plus⟩
    · rw [RingHom.comp_apply, Universal.hom_C, Universal.hom_C, RingHom.id_apply]
    · rw [RingHom.comp_apply, Universal.hom_X, map_sub, map_one, Universal.hom_X,
        add_sub_cancel_right, RingHom.id_apply]
    · rw [RingHom.comp_apply, Universal.hom_C, Universal.hom_C, RingHom.id_apply]
    · rw [RingHom.comp_apply, Universal.hom_X, map_add, map_one, Universal.hom_X,
        sub_add_cancel, RingHom.id_apply]

end Arche.Developments.WhatGoesForX.Claim5
