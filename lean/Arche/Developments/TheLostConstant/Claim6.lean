import Arche.Lessons.Next.N1Cancel.OneShift

set_option autoImplicit false

namespace Arche.Developments.TheLostConstant.Claim6

/-!
Certificate for the claim `m6` of `dev.ring.cancel.one-shift.the-lost-constant`, stated in
the section "They are all alike".
-/

open Arche.Lessons.Next.N1Cancel Arche.Lessons.Next.N1Cancel.OneSided

/-- The claim `m6`, for every ring. It is not assumed that `b a ≠ 1`. -/
theorem certificate (R : Type*) [Ring R] (a b : R) (hab : a * b = 1) :
    -- the rule for products
    (∀ i j k l : ℕ, (j ≤ k → b ^ i * a ^ j * (b ^ k * a ^ l) = b ^ (i + k - j) * a ^ l) ∧
      (k ≤ j → b ^ i * a ^ j * (b ^ k * a ^ l) = b ^ i * a ^ (j - k + l))) ∧
    -- the coefficients that `e` reads off
    (∀ x e : R, x = 2 + 3 * (b * a) + 7 * (b ^ 2 * a) → e = 1 - b * a →
      e * x * e = 2 * e ∧ e * a ^ 2 * x * b * e = 7 * e ∧ e * a * x * b * e = 5 * e) := by
  refine ⟨fun i j k l => ⟨OneShift.mul_rule_ge hab i l, OneShift.mul_rule_le hab i l⟩, ?_⟩
  rintro x e rfl he
  have h1 : a * e = 0 := he ▸ mul_defect hab
  have h2 : e * b = 0 := he ▸ defect_mul hab
  have h3 : e * e = e := he ▸ defect_idem hab
  clear he
  refine ⟨?_, ?_, ?_⟩
  · calc e * (2 + 3 * (b * a) + 7 * (b ^ 2 * a)) * e
        = 2 * (e * e) + 3 * (e * b * (a * e)) + 7 * (e * b * b * (a * e)) := by noncomm_ring
      _ = 2 * e := by simp only [h1, h3, mul_zero, add_zero]
  · calc e * a ^ 2 * (2 + 3 * (b * a) + 7 * (b ^ 2 * a)) * b * e
        = 2 * (e * a * (a * b) * e) + 3 * (e * a * (a * b) * (a * b) * e)
          + 7 * (e * a * (a * b) * b * (a * b) * e) := by noncomm_ring
      _ = 7 * e := by
          simp only [hab, mul_one, mul_assoc, h1, h3, mul_zero, zero_add]
  · calc e * a * (2 + 3 * (b * a) + 7 * (b ^ 2 * a)) * b * e
        = 2 * (e * (a * b) * e) + 3 * (e * (a * b) * (a * b) * e)
          + 7 * (e * (a * b) * b * (a * b) * e) := by noncomm_ring
      _ = 5 * e := by
          simp only [hab, mul_one, h2, h3, zero_mul, mul_zero, add_zero]
          rw [← add_mul]
          norm_num

end Arche.Developments.TheLostConstant.Claim6
