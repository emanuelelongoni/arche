import Mathlib.Algebra.Group.Hom.End
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.WhatARingDoes.Claim3

/-!
Certificate for the claim `m3` of `dev.mod.first.action.what-a-ring-does`, stated in the section
"Adding maps, and doing one after the other", after the definition of a ring.
-/

/-- The claim `m3`. -/
theorem certificate :
    -- if `A` has only the element `0`, there is exactly one map from `A` to `A`, and `0 = 1` in `End(A)`
    (∀ (A : Type*) [AddCommGroup A], (∀ a : A, a = 0) →
      (∃ f : A → A, ∀ g : A → A, g = f) ∧ (0 : AddMonoid.End A) = 1) ∧
    -- in any ring, if `1 = 0`, then `0` is the only element
    (∀ (R : Type*) [Ring R], (1 : R) = 0 → ∀ a : R, a = 0) := by
  refine ⟨fun A _ h => ⟨⟨id, fun g => funext fun a => ?_⟩, DFunLike.ext _ _ fun a => ?_⟩,
    fun R _ h a => ?_⟩
  · rw [h (g a), h (id a)]
  · exact ((h a).symm : (0 : A) = a)
  · rw [← one_mul a, h, zero_mul]

end Arche.Developments.WhatARingDoes.Claim3
