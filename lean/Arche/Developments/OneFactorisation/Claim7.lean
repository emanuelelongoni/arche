import Arche.Lessons.First.W8Division.Factorisation

set_option autoImplicit false

namespace Arche.Developments.OneFactorisation.Claim7

/-!
Certificate for the claim `m7` of `dev.nt.division.exponents.one-factorisation`, the problem "What
cannot be split in the small world".

`M` is the set of positive integers with remainder 1 on division by 4 (`n % 4 = 1`).
-/

/-- The positive integers with remainder 1 on division by 4. -/
def M : Set ℕ := {n | 0 < n ∧ n % 4 = 1}

theorem mem_M {n : ℕ} : n ∈ M ↔ n % 4 = 1 := ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩

/-- The remainder of a product on division by 4. -/
theorem mul_mod_four (a b : ℕ) : a * b % 4 = (a % 4) * (b % 4) % 4 := Nat.mul_mod a b 4

/-- A number with remainder 3 has a prime factor with remainder 3, and the quotient has
remainder 1. -/
theorem exists_prime_three (k : ℕ) (hk : k % 4 = 3) :
    ∃ q j : ℕ, q.Prime ∧ q % 4 = 3 ∧ j % 4 = 1 ∧ k = q * j := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    obtain ⟨p, hp, j, rfl⟩ := Nat.exists_prime_and_dvd (n := k) (by omega)
    have hmod := mul_mod_four p j
    have h1 : p % 4 < 4 := Nat.mod_lt _ (by norm_num)
    have h2 : j % 4 < 4 := Nat.mod_lt _ (by norm_num)
    rw [hk] at hmod
    have hcases : (p % 4 = 3 ∧ j % 4 = 1) ∨ (p % 4 = 1 ∧ j % 4 = 3) := by
      generalize p % 4 = x at *
      generalize j % 4 = y at *
      interval_cases x <;> interval_cases y <;> omega
    rcases hcases with ⟨hp3, hj⟩ | ⟨hp1, hj⟩
    · exact ⟨p, j, hp, hp3, hj, rfl⟩
    · obtain ⟨q, i, hq, hq3, hi, rfl⟩ := ih j (by nlinarith [hp.two_le, show 0 < j by omega]) hj
      exact ⟨q, p * i, hq, hq3, by rw [mul_mod_four, hp1, hi], by ring⟩

/-- The claim `m7`. -/
theorem certificate (n : ℕ) (hn : n ∈ M) (h1 : 1 < n) :
    -- n is not a product of two members other than 1 ...
    (¬ ∃ a ∈ M, ∃ b ∈ M, a ≠ 1 ∧ b ≠ 1 ∧ n = a * b) ↔
      -- ... if and only if n is prime, or a product of two primes, equal or not, that both have
      -- remainder 3 on division by 4
      (n.Prime ∨ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ n = p * q) := by
  rw [mem_M] at hn
  constructor
  · intro hsplit
    refine or_iff_not_imp_left.mpr fun hnp => ?_
    obtain ⟨p, hp, k, rfl⟩ := Nat.exists_prime_and_dvd (n := n) (by omega)
    have hk1 : k ≠ 1 := by rintro rfl; exact hnp (by simpa using hp)
    have hmod := mul_mod_four p k
    have hx : p % 4 < 4 := Nat.mod_lt _ (by norm_num)
    have hy : k % 4 < 4 := Nat.mod_lt _ (by norm_num)
    rw [hn] at hmod
    have hcases : (p % 4 = 1 ∧ k % 4 = 1) ∨ (p % 4 = 3 ∧ k % 4 = 3) := by
      generalize p % 4 = x at *
      generalize k % 4 = y at *
      interval_cases x <;> interval_cases y <;> omega
    rcases hcases with ⟨hp1, hk⟩ | ⟨hp3, hk⟩
    · exact absurd ⟨p, mem_M.mpr hp1, k, mem_M.mpr hk, hp.ne_one, hk1, rfl⟩ hsplit
    · obtain ⟨q, j, hq, hq3, hj, rfl⟩ := exists_prime_three k hk
      -- a third part would split n
      have hj1 : j = 1 := by
        by_contra hj1
        refine hsplit ⟨p * q, mem_M.mpr (by rw [mul_mod_four, hp3, hq3]), j, mem_M.mpr hj, ?_, hj1,
          by ring⟩
        exact fun h => hp.ne_one (Nat.eq_one_of_mul_eq_one_right h)
      exact ⟨p, q, hp, hq, hp3, hq3, by rw [hj1, mul_one]⟩
  · rintro (hp | ⟨p, q, hp, hq, hp3, hq3, rfl⟩) ⟨a, ha, b, hb, ha1, hb1, h⟩
    · exact Nat.not_prime_mul ha1 hb1 (h ▸ hp)
    · rw [mem_M] at ha hb
      -- p divides one of the two, which then is p itself
      have key : ∀ a b : ℕ, a % 4 = 1 → b ≠ 1 → p * q = a * b → ¬ p ∣ a := by
        rintro _ b ha hb1 h ⟨c, rfl⟩
        have hq' : q = c * b := Nat.eq_of_mul_eq_mul_left hp.pos (by rw [h, mul_assoc])
        have hc : c = 1 := by
          by_contra hc
          exact Nat.not_prime_mul hc hb1 (hq' ▸ hq)
        rw [hc, mul_one] at ha
        omega
      rcases hp.dvd_mul.mp (h ▸ dvd_mul_right p q) with hd | hd
      · exact key a b ha hb1 h hd
      · exact key b a hb ha1 (h.trans (mul_comm a b)) hd

end Arche.Developments.OneFactorisation.Claim7
