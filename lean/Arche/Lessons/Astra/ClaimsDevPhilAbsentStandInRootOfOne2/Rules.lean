import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevPhilAbsentStandInRootOfOne2.Rules

theorem cut_off :
    (5 : ℕ) - 3 = 2 ∧ (5 : ℕ) - 3 + 3 = 5 ∧
    (2 : ℕ) - 3 = 0 ∧ (2 : ℕ) - 3 + 3 = 3 ∧ (2 : ℕ) - 3 + 3 ≠ 2 ∧
    (2 : ℕ) + 3 = 5 ∧ (2 : ℕ) + 3 - 3 = 2 ∧
    (∀ a b : ℕ, a - b + b = a ↔ b ≤ a) ∧
    (∀ a b : ℕ, a + b - b = a) :=
  ⟨rfl, rfl, rfl, rfl, by decide, rfl, rfl, fun a b => by omega, Nat.add_sub_cancel⟩

theorem first_wrong_step :
    Real.sqrt (-4) = 0 ∧ (0 : ℝ) * 0 = 0 ∧
    Real.sqrt (-4) * Real.sqrt (-4) = 0 ∧
    Real.sqrt (-4) * Real.sqrt (-4) ≠ -4 ∧
    (∀ x : ℝ, Real.sqrt x * Real.sqrt x = x ↔ 0 ≤ x) ∧
    (∀ z : ℝ, z = 0 → z = -4 → (0 : ℝ) = -4) ∧
    (0 : ℝ) ≠ -4 := by
  have root : Real.sqrt (-4) = 0 := Real.sqrt_eq_zero_of_nonpos (by norm_num)
  refine ⟨root, mul_zero _, by rw [root, mul_zero], by norm_num [root],
    ?_, fun _ h k => h.symm.trans k, by norm_num⟩
  intro x
  refine ⟨fun h => ?_, Real.mul_self_sqrt⟩
  rw [← h]
  exact mul_self_nonneg _

end Arche.Lessons.Astra.ClaimsDevPhilAbsentStandInRootOfOne2.Rules
