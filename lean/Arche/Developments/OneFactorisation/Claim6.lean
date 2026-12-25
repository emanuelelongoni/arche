import Mathlib.Algebra.Order.Field.Power
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.OneFactorisation.Claim6

/-!
Certificate for the claim `m6` of `dev.nt.division.exponents.one-factorisation`, stated in the
problem "Why a piano is never in tune". The exponents `m` and `n` are integers.
-/

/-- A power of 3 with exponent at least 1 is not a power of 2 with an integer exponent. -/
theorem three_pow_ne (m : ℕ) (hm : 1 ≤ m) (k : ℤ) : (3 : ℚ) ^ m ≠ 2 ^ k := by
  intro h
  rcases Int.eq_nat_or_neg k with ⟨j, rfl | rfl⟩
  · rw [zpow_natCast] at h
    have h' : 3 ^ m = 2 ^ j := by exact_mod_cast h
    -- 3 divides the left side and not the right side
    have : 3 ∣ 2 ^ j := h' ▸ dvd_pow_self 3 (by omega)
    have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three this
    omega
  · rw [zpow_neg, zpow_natCast, ← one_div, eq_div_iff (by positivity)] at h
    have h' : 3 ^ m * 2 ^ j = 1 := by exact_mod_cast h
    have := Nat.eq_one_of_mul_eq_one_right h'
    have : 3 ∣ 1 := this ▸ dvd_pow_self 3 (by omega)
    omega

/-- The claim `m6`. -/
theorem certificate :
    -- pure fifths never come back: (3/2)^m ≠ 2^n for integers m >= 1 and n
    (∀ m n : ℤ, 1 ≤ m → (3 / 2 : ℚ) ^ m ≠ 2 ^ n) ∧
    -- twelve fifths against seven octaves
    ((3 / 2 : ℚ) ^ 12 / 2 ^ 7 = 531441 / 524288 ∧
      (1.0136 : ℚ) < 531441 / 524288 ∧ (531441 / 524288 : ℚ) < 1.0137) := by
  refine ⟨fun m n hm h => ?_, by norm_num, by norm_num, by norm_num⟩
  lift m to ℕ using by omega
  refine three_pow_ne m (by omega) (n + m) ?_
  rw [zpow_natCast, div_pow, div_eq_iff (by positivity)] at h
  rw [h, zpow_add₀ (by norm_num), zpow_natCast]

end Arche.Developments.OneFactorisation.Claim6
