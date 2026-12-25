import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.WhatIsAValue.Claim1

/-!
Certificate for the claim `m1` of `dev.ring.points.first.what-is-a-value`, stated in the opening.
-/

/-- Two integers that are congruent modulo infinitely many primes are equal. -/
theorem eq_of_infinite {a b : ℤ} (h : {p : ℕ | p.Prime ∧ a ≡ b [ZMOD p]}.Infinite) : a = b := by
  by_contra hab
  have h0 : (b - a).natAbs ≠ 0 := by omega
  refine h ((Set.finite_Iic (b - a).natAbs).subset fun p hp => ?_)
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero h0) (Int.natCast_dvd.1 (Int.modEq_iff_dvd.1 hp.2))

/-- The primes that divide `60`. -/
theorem primes_sixty (p : ℕ) (hp : p.Prime) : p ∣ 60 ↔ p = 2 ∨ p = 3 ∨ p = 5 := by
  constructor
  · intro h
    rw [show 60 = 2 * 2 * 3 * 5 by norm_num, hp.dvd_mul, hp.dvd_mul, hp.dvd_mul,
      Nat.prime_dvd_prime_iff_eq hp Nat.prime_two, Nat.prime_dvd_prime_iff_eq hp Nat.prime_three,
      Nat.prime_dvd_prime_iff_eq hp Nat.prime_five] at h
    tauto
  · rintro (rfl | rfl | rfl) <;> norm_num

/-- The claim `m1`. -/
theorem certificate :
    [2, 3, 5, 7, 11, 13, 17].map (fun p => 60 % p) = [0, 0, 0, 4, 5, 8, 9] ∧
    (∀ p : ℕ, p.Prime → (p ∣ 60 ↔ p = 2 ∨ p = 3 ∨ p = 5)) ∧
    (∀ p : ℕ, p.Prime → (((p : ℤ) ∣ 30 ↔ (p : ℤ) ∣ 60) ∧ ((p : ℤ) ∣ -60 ↔ (p : ℤ) ∣ 60))) ∧
    ∀ a b : ℤ, {p : ℕ | p.Prime ∧ a ≡ b [ZMOD p]}.Infinite → a = b := by
  refine ⟨by decide, primes_sixty, fun p hp => ⟨⟨fun h => ?_, fun h => ?_⟩, dvd_neg⟩,
    fun a b => eq_of_infinite⟩
  · exact h.trans (by norm_num)
  · have h' : p ∣ 60 := by exact_mod_cast h
    rcases (primes_sixty p hp).1 h' with rfl | rfl | rfl <;> norm_num

end Arche.Developments.WhatIsAValue.Claim1
