import Mathlib.Algebra.Group.Hom.End
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.WhatARingDoes.Claim1

/-!
Certificate for the claim `m1` of `dev.mod.first.action.what-a-ring-does`, stated in the opening.

`AddMonoid.End (ℤ × ℤ)` is Mathlib's ring of additive maps of `ℤ²`: sums are taken value by value,
and the product `f * g` does first `g` and then `f`.
-/

/-- The quarter turn `T(x, y) = (-y, x)` of `ℤ²`. -/
def T : AddMonoid.End (ℤ × ℤ) where
  toFun v := (-v.2, v.1)
  map_zero' := rfl
  map_add' v w := by ext <;> simp [add_comm]

theorem T_apply (x y : ℤ) : T (x, y) = (-y, x) := rfl

theorem T_sq : T ^ 2 = -1 := by
  rw [pow_two]
  exact DFunLike.ext _ _ fun v => rfl

/-- `1 + 2T + T² = 2T`, because `T² = -1`. -/
theorem step_sq : (1 + T) ^ 2 = 2 * T := by
  have h : (1 + T) ^ 2 = 1 + 2 * T + T ^ 2 := by noncomm_ring
  rw [h, T_sq]; abel

theorem step_four : (1 + T) ^ 4 = -4 := by
  have h : (1 + T) ^ 4 = ((1 + T) ^ 2) ^ 2 := by rw [← pow_mul]
  have h' : (2 * T) ^ 2 = 4 * T ^ 2 := by noncomm_ring
  rw [h, step_sq, h', T_sq]; exact mul_neg_one (4 : AddMonoid.End (ℤ × ℤ))

theorem step_eight : (1 + T) ^ 8 = 16 := by
  have h : (1 + T) ^ 8 = ((1 + T) ^ 4) ^ 2 := by rw [← pow_mul]
  rw [h, step_four]; norm_num

/-- The claim `m1`. -/
theorem certificate :
    (∀ x y : ℤ, T (x, y) = (-y, x)) ∧
    T ^ 2 = -1 ∧ (1 + T) ^ 2 = 2 * T ∧ (1 + T) ^ 4 = -4 ∧ (1 + T) ^ 8 = 16 ∧
    -- one step and two steps from the point `(3, 1)`
    (1 + T : AddMonoid.End (ℤ × ℤ)) (3, 1) = (2, 4) ∧
    ((1 + T) ^ 2 : AddMonoid.End (ℤ × ℤ)) (3, 1) = (-2, 6) ∧
    -- eight steps `v ↦ v + T v`, one after the other, from `(1, 0)`
    (fun v : ℤ × ℤ => v + T v)^[8] (1, 0) = (16, 0) ∧
    -- and from any point: the same point, sixteen times as far out
    (∀ x y : ℤ, ((1 + T) ^ 8 : AddMonoid.End (ℤ × ℤ)) (x, y) = (16 * x, 16 * y)) := by
  refine ⟨T_apply, T_sq, step_sq, step_four, step_eight, by decide, ?_, by decide, fun x y => ?_⟩
  · rw [step_sq, two_mul]; decide
  · rw [step_eight]
    have h : (16 : AddMonoid.End (ℤ × ℤ)) (x, y) = (16 : ℕ) • (x, y) := rfl
    rw [h]; ext <;> simp

end Arche.Developments.WhatARingDoes.Claim1
