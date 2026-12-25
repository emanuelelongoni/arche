import Mathlib.Algebra.Group.Hom.End
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.WhatARingDoes.Claim5

/-!
Certificate for the claim `m5` of `dev.mod.first.action.what-a-ring-does`, stated in the section
"Letting a ring act". An action that need not obey the law `1a = a` is a function `act : R → A → A`.
-/

/-- The action in which every scalar sends everything to `0`. -/
def nothing (R A : Type*) [AddCommGroup A] : R → A → A := fun _ _ => 0

/-- The map `J(a) = 2a` on `ℤ/5`. -/
def J : AddMonoid.End (ZMod 5) := AddMonoidHom.mulLeft 2

theorem J_apply (a : ZMod 5) : J a = 2 * a := rfl

theorem J_sq : J ^ 2 = -1 := by
  rw [pow_two]
  refine DFunLike.ext _ _ fun a => ?_
  change 2 * (2 * a) = -a
  revert a; decide

/-- The claim `m5`. -/
theorem certificate :
    -- on `ℤ/5` the map `a ↦ 2a` is additive, and its square is `-1`
    ((∀ a, J a = 2 * a) ∧ (∀ a b, J (a + b) = J a + J b) ∧ J ^ 2 = -1) ∧
    -- if `ra = 0` for all `r` and `a`, three laws of a module hold
    (∀ (R A : Type*) [Ring R] [AddCommGroup A],
      (∀ (r : R) (a b : A), nothing R A r (a + b) = nothing R A r a + nothing R A r b) ∧
      (∀ (r s : R) (a : A), nothing R A (r + s) a = nothing R A r a + nothing R A s a) ∧
      (∀ (r s : R) (a : A), nothing R A (r * s) a = nothing R A r (nothing R A s a)) ∧
      -- and `1a = a` fails if `A` has an element other than `0`
      ((∃ a : A, a ≠ 0) → ¬ ∀ a : A, nothing R A 1 a = a)) := by
  refine ⟨⟨J_apply, map_add J, J_sq⟩, fun R A _ _ =>
    ⟨fun _ _ _ => (add_zero 0).symm, fun _ _ _ => (add_zero 0).symm, fun _ _ _ => rfl, ?_⟩⟩
  rintro ⟨a, ha⟩ h
  exact ha (h a).symm

end Arche.Developments.WhatARingDoes.Claim5
