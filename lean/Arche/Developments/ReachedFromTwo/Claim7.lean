import Mathlib.Data.Int.GCD
import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.ReachedFromTwo.Claim7

/-!
Certificate for the claim `m7` of `dev.nt.division.linear-equation.reached-from-two`, stated in the
problem "Euclid one floor up". The numbers `2 ^ m - 1` are taken as integers.
-/

/-- The step of the solution: taking a multiple of `2 ^ n - 1` away. -/
theorem step (n q r : ℕ) :
    (2 : ℤ) ^ (q * n + r) - 1 = 2 ^ r * (2 ^ (q * n) - 1) + (2 ^ r - 1) := by
  rw [pow_add]
  ring

theorem dvd_multiple (n q : ℕ) : (2 : ℤ) ^ n - 1 ∣ 2 ^ (q * n) - 1 := by
  rw [mul_comm, pow_mul]
  simpa using sub_dvd_pow_sub_pow ((2 : ℤ) ^ n) 1 q

theorem gcd_eq (m n : ℕ) : (Int.gcd (2 ^ m - 1) (2 ^ n - 1) : ℤ) = 2 ^ m.gcd n - 1 := by
  have cast : ∀ j : ℕ, ((2 ^ j - 1 : ℕ) : ℤ) = 2 ^ j - 1 := fun j => by
    rw [Nat.cast_sub Nat.one_le_two_pow]
    push_cast
    rfl
  rw [← cast m, ← cast n, ← cast (m.gcd n), Int.gcd_natCast_natCast,
    Nat.pow_sub_one_gcd_pow_sub_one]

/-- The claim `m7`. -/
theorem certificate :
    -- for `m, n ≥ 1` the greatest common divisor of `2^m - 1` and `2^n - 1` is `2^gcd(m, n) - 1`
    (∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
      (Int.gcd (2 ^ m - 1) (2 ^ n - 1) : ℤ) = 2 ^ m.gcd n - 1 ∧
      IsGreatest {t : ℤ | t ∣ 2 ^ m - 1 ∧ t ∣ 2 ^ n - 1} (2 ^ m.gcd n - 1)) ∧
    -- if `m = qn + r`, then `2^m - 1 = 2^r (2^(qn) - 1) + (2^r - 1)`
    (∀ m n q r : ℕ, m = q * n + r →
      (2 : ℤ) ^ m - 1 = 2 ^ r * (2 ^ (q * n) - 1) + (2 ^ r - 1)) ∧
    -- and `2^n - 1` divides `2^(qn) - 1`
    (∀ n q : ℕ, (2 : ℤ) ^ n - 1 ∣ 2 ^ (q * n) - 1) := by
  refine ⟨fun m n hm hn => ⟨gcd_eq m n, ?_⟩, ?_, dvd_multiple⟩
  · rw [← gcd_eq m n]
    refine ⟨⟨Int.gcd_dvd_left .., Int.gcd_dvd_right ..⟩, fun t ht => ?_⟩
    refine Int.le_of_dvd ?_ (Int.dvd_coe_gcd ht.1 ht.2)
    rw [gcd_eq m n, sub_pos]
    exact one_lt_pow₀ one_lt_two (Nat.gcd_pos_of_pos_left n hm).ne'
  · rintro m n q r rfl
    exact step n q r

end Arche.Developments.ReachedFromTwo.Claim7
