import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.WhichPairs.Claim7

/-!
Certificate for the claim `m7` of `dev.ring.factoring.quartic.which-pairs`, stated in
the problem "A formula that gives only one prime".
-/

/-- `n ^ 4 + 4 b ^ 4` as a product of two whole numbers. -/
theorem split_int (n b : ℤ) :
    n ^ 4 + 4 * b ^ 4 = ((n - b) ^ 2 + b ^ 2) * ((n + b) ^ 2 + b ^ 2) := by ring

/-- If `n ≥ 1` and `b ≥ 1` and `n ^ 4 + 4 b ^ 4` is a prime number, then `n = b = 1`. -/
theorem eq_one_of_prime {n b : ℕ} (hn : 1 ≤ n) (hb : 1 ≤ b)
    (hp : (n ^ 4 + 4 * b ^ 4).Prime) : n = 1 ∧ b = 1 := by
  have hp' : Prime ((n : ℤ) ^ 4 + 4 * (b : ℤ) ^ 4) := by
    exact_mod_cast Nat.prime_iff_prime_int.1 hp
  have hn' : (1 : ℤ) ≤ n := by exact_mod_cast hn
  have hb' : (1 : ℤ) ≤ b := by exact_mod_cast hb
  have h1 : ((n : ℤ) - b) ^ 2 + (b : ℤ) ^ 2 = 1 := by
    rcases hp'.irreducible.isUnit_or_isUnit (split_int n b) with hu | hu
    · rcases Int.isUnit_iff.1 hu with h | h
      · exact h
      · nlinarith [sq_nonneg ((n : ℤ) - b), sq_nonneg (b : ℤ)]
    · rcases Int.isUnit_iff.1 hu with h | h <;> nlinarith
  have hb1 : (b : ℤ) = 1 := by nlinarith [sq_nonneg ((n : ℤ) - b)]
  rw [hb1] at h1
  have h2 : ((n : ℤ) - 1) ^ 2 = 0 := by linarith
  have h3 : (n : ℤ) - 1 = 0 := pow_eq_zero_iff two_ne_zero |>.1 h2
  exact ⟨by exact_mod_cast (by linarith : (n : ℤ) = 1), by exact_mod_cast hb1⟩

/-- The claim `m7`. For whole `n ≥ 1`, `n ^ 4 + 4` is a prime number exactly for `n = 1`, and
`n ^ 4 + 4 ^ n` is one exactly for `n = 1`. Both numbers are then `5`. -/
theorem certificate :
    (∀ n : ℕ, 1 ≤ n → ((n ^ 4 + 4).Prime ↔ n = 1)) ∧
    (∀ n : ℕ, 1 ≤ n → ((n ^ 4 + 4 ^ n).Prime ↔ n = 1)) ∧
    1 ^ 4 + 4 = 5 ∧ 1 ^ 4 + 4 ^ 1 = 5 := by
  refine ⟨fun n hn => ⟨fun hp => ?_, ?_⟩, fun n hn => ⟨fun hp => ?_, ?_⟩, rfl, rfl⟩
  · exact (eq_one_of_prime hn le_rfl (by simpa using hp)).1
  · rintro rfl
    norm_num
  · rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · -- an even number greater than `2`
      exfalso
      have hk : 2 * k ≠ 0 := by omega
      have h2 : 2 ∣ (2 * k) ^ 4 + 4 ^ (2 * k) :=
        dvd_add (dvd_pow (dvd_mul_right 2 k) (by norm_num))
          (dvd_pow (by norm_num) hk)
      have h3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 h2
      have h4 : 4 ^ 1 ≤ 4 ^ (2 * k) := Nat.pow_le_pow_right (by norm_num) hn
      omega
    · have e : 4 ^ (2 * k + 1) = 4 * (2 ^ k) ^ 4 := by
        rw [pow_succ, pow_mul, ← pow_mul 2 k 4, mul_comm k 4, pow_mul 2 4 k]
        norm_num
        ring
      rw [e] at hp
      exact (eq_one_of_prime hn Nat.one_le_two_pow hp).1
  · rintro rfl
    norm_num

end Arche.Developments.WhichPairs.Claim7
