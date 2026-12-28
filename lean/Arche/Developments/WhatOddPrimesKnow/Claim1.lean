import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.WhatOddPrimesKnow.Claim1

/-!
Certificate for the claim `m1` of `dev.ring.spec.touching.what-odd-primes-know`, stated in the first
two paragraphs.
-/

/-- If arbitrarily large primes divide an integer, it is `0`: a prime above `|n|` does not divide
`n ≠ 0`. -/
theorem eq_zero {n : ℤ} (h : ∀ m : ℕ, ∃ p : ℕ, m < p ∧ (p : ℤ) ∣ n) : n = 0 := by
  by_contra hn
  obtain ⟨p, hp, hd⟩ := h n.natAbs
  exact absurd (Nat.le_of_dvd (Int.natAbs_pos.2 hn) (Int.natCast_dvd.1 hd)) (by omega)

/-- The claim `m1`. -/
theorem certificate :
    -- divisible by all odd primes: the number is 0, and it is even
    (∀ n : ℤ, (∀ p : ℕ, p.Prime → Odd p → (p : ℤ) ∣ n) → n = 0 ∧ Even n) ∧
    -- divisible by all primes greater than 1000: the same
    (∀ n : ℤ, (∀ p : ℕ, p.Prime → 1000 < p → (p : ℤ) ∣ n) → n = 0 ∧ Even n) ∧
    -- the reason: a prime greater than `|n|` does not divide `n ≠ 0`, and there are such primes
    (∀ n : ℤ, n ≠ 0 → ∀ p : ℕ, p.Prime → |n| < p → ¬ (p : ℤ) ∣ n) ∧
    (∀ n : ℤ, ∃ p : ℕ, p.Prime ∧ |n| < p) ∧
    -- 105 is divisible by 3, 5 and 7, and it is odd
    ((3 : ℤ) ∣ 105 ∧ (5 : ℤ) ∣ 105 ∧ (7 : ℤ) ∣ 105 ∧ Odd (105 : ℤ)) := by
  refine ⟨fun n h => ?_, fun n h => ?_, fun n hn p _ hlt hd => ?_, fun n => ?_, by decide⟩
  · have h0 : n = 0 := eq_zero fun m => by
      obtain ⟨p, hle, hp⟩ := Nat.exists_infinite_primes (m + 3)
      exact ⟨p, by omega, h p hp (hp.odd_of_ne_two (by omega))⟩
    exact ⟨h0, h0 ▸ Even.zero⟩
  · have h0 : n = 0 := eq_zero fun m => by
      obtain ⟨p, hle, hp⟩ := Nat.exists_infinite_primes (m + 1001)
      exact ⟨p, by omega, h p hp (by omega)⟩
    exact ⟨h0, h0 ▸ Even.zero⟩
  · exact hn (Int.eq_zero_of_abs_lt_dvd hd hlt)
  · obtain ⟨p, hle, hp⟩ := Nat.exists_infinite_primes (n.natAbs + 1)
    exact ⟨p, hp, by rw [Int.abs_eq_natAbs]; exact_mod_cast hle⟩

end Arche.Developments.WhatOddPrimesKnow.Claim1
