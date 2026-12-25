import Arche.Lessons.Next.N1Cancel.OneSided

set_option autoImplicit false

namespace Arche.Developments.TheLostConstant.Claim3

/-!
Certificate for the claim `m3` of `dev.ring.cancel.one-shift.the-lost-constant`, stated in
the section "One too many".
-/

open Arche.Lessons.Next.N1Cancel.OneSided

/-- The claim `m3`, for every ring. -/
theorem certificate (R : Type*) [Ring R] :
    (∀ a b e : R, a * b = 1 → b * a ≠ 1 → e = 1 - b * a →
      -- `b` and the `b + e a ^ n` are right inverses of `a`, pairwise different
      (a * b = 1 ∧ ∀ n : ℕ, a * (b + e * a ^ n) = 1) ∧
      ((∀ n : ℕ, b + e * a ^ n ≠ b) ∧ ∀ m n : ℕ, m ≠ n → b + e * a ^ m ≠ b + e * a ^ n) ∧
      -- all right inverses
      (∀ c : R, a * c = 1 ↔ ∃ x, c = b + e * x) ∧
      -- if `1 + 1 = 0`, the second multiple of `e` gives nothing new
      ((1 + 1 : R) = 0 → b + 2 * e = b)) ∧
    -- if `a` has exactly one right inverse, it is a unit
    (∀ a : R, (∃! x, a * x = 1) → IsUnit a) := by
  refine ⟨?_, (manyInverses R).2.2⟩
  rintro a b e hab hba rfl
  refine ⟨⟨hab, right_inverse hab⟩, ⟨fun n h => ?_, fun m n hmn h => hmn (injective hab hba h)⟩,
    right_inverse_iff hab, fun h => ?_⟩
  · have h1 : (1 - b * a) * a ^ n = 0 := by simpa using h
    refine defect_ne_zero hba ?_
    calc 1 - b * a = (1 - b * a) * a ^ n * b ^ n := by
          rw [mul_assoc, pow_mul_pow_eq_one n hab, mul_one]
      _ = 0 := by rw [h1, zero_mul]
  · rw [← one_add_one_eq_two, h, zero_mul, add_zero]

end Arche.Developments.TheLostConstant.Claim3
