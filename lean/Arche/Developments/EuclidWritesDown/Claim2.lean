import Arche.Developments.EuclidWritesDown.Common

set_option autoImplicit false

namespace Arche.Developments.EuclidWritesDown.Claim2

/-!
Certificate for the claim `m2` of `dev.nt.digits.euclid.what-euclid-writes-down`.
-/

/-- The fraction that belongs to a list of quotients, calculated from the end. -/
def fractionOf : List ℕ → ℚ
  | [] => 0
  | q :: l => q + (fractionOf l)⁻¹

/-- The list of quotients determines the fraction (with `a / 0 = 0`). -/
theorem fractionOf_quotients (b : ℕ) : ∀ a : ℕ, fractionOf (quotients a b) = a / b := by
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    intro a
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp [quotients_zero, fractionOf]
    · rw [quotients_pos a hb, fractionOf, ih _ (Nat.mod_lt a hb) b, inv_div]
      have e : (a : ℚ) = b * (a / b : ℕ) + (a % b : ℕ) := by
        exact_mod_cast (Nat.div_add_mod a b).symm
      have b0 : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
      rw [eq_div_iff b0, add_mul, div_mul_cancel₀ _ b0]
      linear_combination -e

/-- Two pairs with the same ratio have the same quotients. -/
theorem same_quotients (b : ℕ) : ∀ a c d : ℕ, 0 < a → 0 < c → a * d = c * b →
    quotients a b = quotients c d := by
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    intro a c d ha hc h
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · have : d = 0 := by simpa [ha.ne'] using h
      rw [this, quotients_zero, quotients_zero]
    · have hd : 0 < d := by
        rcases Nat.eq_zero_or_pos d with rfl | hd
        · have : 0 < c * b := Nat.mul_pos hc hb
          omega
        · exact hd
      have q : a / b = c / d := by
        rw [← Nat.mul_div_mul_right a b hd, h, Nat.mul_comm b d, Nat.mul_div_mul_right c d hb]
      have r : b * (c % d) = d * (a % b) := by
        have e1 := Nat.div_add_mod a b
        have e2 := Nat.div_add_mod c d
        rw [← q] at e2
        zify at e1 e2 h ⊢
        linear_combination b * e2 - d * e1 - h
      rw [quotients_pos a hb, quotients_pos c hd, q, ih _ (Nat.mod_lt a hb) b d _ hb hd r]

/-- The claim `m2`. -/
theorem certificate (a b c d : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) :
    quotients a b = quotients c d ↔ (a / b : ℚ) = c / d := by
  constructor
  · intro h
    rw [← fractionOf_quotients, ← fractionOf_quotients, h]
  · intro h
    rw [div_eq_div_iff (by exact_mod_cast (show b ≠ 0 by omega))
      (by exact_mod_cast (show d ≠ 0 by omega))] at h
    exact same_quotients b a c d ha hc (by exact_mod_cast h)

end Arche.Developments.EuclidWritesDown.Claim2
