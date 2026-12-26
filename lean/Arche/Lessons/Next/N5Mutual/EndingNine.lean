import Mathlib
import Arche.Lessons.Next.N5Mutual.Examples

/-!
# Infinitely many primes end in nine

The prime divisors of `5x² - 1` for even `x ≠ 0` end in `1` or `9`, and the number itself ends in
`9`. This is the solution `x.nt.mutual.ending-nine.solution`.
-/

namespace Arche.Lessons.Next.N5Mutual.EndingNine
open Finset

/-- Step 1. Every prime divisor of `5x² - 1`, for even `x`, ends in `1` or `9`. -/
theorem step1 {x : ℤ} (hx : Even x) {p : ℕ} (hp : p.Prime) (h : (p : ℤ) ∣ 5 * x ^ 2 - 1) :
    p % 10 = 1 ∨ p % 10 = 9 := by
  have ho : Odd p := by
    refine hp.odd_of_ne_two ?_
    rintro rfl
    obtain ⟨y, rfl⟩ := hx
    obtain ⟨c, hc⟩ := h
    have : 5 * (y + y) ^ 2 = 2 * (10 * y ^ 2) := by ring
    push_cast at hc
    omega
  have h5 : p ≠ 5 := by
    rintro rfl
    obtain ⟨c, hc⟩ := h
    push_cast at hc
    omega
  have e : ((5 * x ^ 2 - 1 : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
  push_cast at e
  have sq : IsSquare (5 : ZMod p) := ⟨5 * x, by linear_combination -5 * e⟩
  exact (Examples.five_digit hp ho h5).mp sq

/-- A product of numbers that end in `1` ends in `1`. -/
lemma prod_one (l : List ℕ) (h : ∀ m ∈ l, m % 10 = 1) : l.prod % 10 = 1 := by
  induction l with
  | nil => rfl
  | cons m l ih =>
    rw [List.prod_cons, Nat.mul_mod, h m (by simp), ih fun k hk => h k (by simp [hk])]

/-- `5x² - 1` ends in `9` for even `x`. -/
lemma ends {x : ℕ} (hx : Even x) (h0 : x ≠ 0) : (5 * x ^ 2 - 1) % 10 = 9 := by
  obtain ⟨y, rfl⟩ := hx
  have : 5 * (y + y) ^ 2 = 10 * (2 * y ^ 2) := by ring
  have : 0 < y ^ 2 := pow_pos (by omega) 2
  omega

/-- Step 2. One of the prime divisors of `5x² - 1` ends in `9`. -/
theorem step2 {x : ℕ} (hx : Even x) (h0 : x ≠ 0) :
    ∃ p : ℕ, p.Prime ∧ p ∣ 5 * x ^ 2 - 1 ∧ p % 10 = 9 := by
  have e := ends hx h0
  by_contra no
  push Not at no
  have ne : 5 * x ^ 2 - 1 ≠ 0 := by omega
  have pos : 1 ≤ 5 * x ^ 2 := by omega
  have := prod_one (5 * x ^ 2 - 1).primeFactorsList fun p hp => by
    have pp := Nat.prime_of_mem_primeFactorsList hp
    have pd := Nat.dvd_of_mem_primeFactorsList hp
    have := step1 (x := x) (by exact_mod_cast hx) pp (by
      have : (p : ℤ) ∣ ((5 * x ^ 2 - 1 : ℕ) : ℤ) := by exact_mod_cast pd
      rwa [Nat.cast_sub pos] at this)
    exact this.resolve_right (no p pp pd)
  rw [Nat.prod_primeFactorsList ne] at this
  omega

/-- Step 3. For every finite list of primes there is a prime that ends in `9` and is not on it. -/
theorem step3 (s : Finset ℕ) (hs : ∀ r ∈ s, r.Prime) : ∃ p ∉ s, p.Prime ∧ p % 10 = 9 := by
  have pos : 0 < ∏ r ∈ s, r := prod_pos fun r hr => (hs r hr).pos
  have x0 : 2 * ∏ r ∈ s, r ≠ 0 := by omega
  obtain ⟨p, hp, hd, h9⟩ := step2 (x := 2 * ∏ r ∈ s, r) (even_two_mul _) x0
  refine ⟨p, fun mem => ?_, hp, h9⟩
  have d : p ∣ 5 * (2 * ∏ r ∈ s, r) ^ 2 :=
    (((dvd_prod_of_mem (fun r => r) mem).mul_left 2).pow two_ne_zero).mul_left 5
  have : 1 ≤ 5 * (2 * ∏ r ∈ s, r) ^ 2 := by
    have := pow_pos (Nat.pos_of_ne_zero x0) 2
    omega
  exact hp.one_lt.ne' (Nat.dvd_one.mp ((Nat.dvd_sub_iff_right this d).mp hd))

/-- `x.nt.mutual.ending-nine.solution`: parts (a) and (b), the finite form of (b), and the numbers
of the remark. -/
theorem endingNine :
    (∀ x : ℤ, Even x → x ≠ 0 → ∀ p : ℕ, p.Prime → (p : ℤ) ∣ 5 * x ^ 2 - 1 →
      p % 10 = 1 ∨ p % 10 = 9) ∧
    {p : ℕ | p.Prime ∧ p % 10 = 9}.Infinite ∧
    (∀ s : Finset ℕ, (∀ r ∈ s, r.Prime) → ∃ p ∉ s, p.Prime ∧ p % 10 = 9) ∧
    (5 * 2 ^ 2 - 1 = 19 ∧ 5 * 4 ^ 2 - 1 = 79 ∧ 5 * 6 ^ 2 - 1 = 179 ∧ 5 * 8 ^ 2 - 1 = 319 ∧
      319 = 11 * 29 ∧ Nat.Prime 19 ∧ Nat.Prime 79 ∧ Nat.Prime 179 ∧ Nat.Prime 11 ∧
      Nat.Prime 29) ∧
    (∀ c : ZMod 10, c ^ 2 = 1 ↔ c = 1 ∨ c = 9) := by
  refine ⟨fun x hx _ p hp h => step1 hx hp h, fun fin => ?_, step3, by norm_num, by decide⟩
  obtain ⟨p, no, hp⟩ := step3 fin.toFinset fun r hr => (fin.mem_toFinset.mp hr).1
  exact no (fin.mem_toFinset.mpr hp)

end Arche.Lessons.Next.N5Mutual.EndingNine
