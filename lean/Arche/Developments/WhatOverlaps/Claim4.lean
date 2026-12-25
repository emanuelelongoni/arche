import Arche.Lessons.First.W9Counting.Overlaps

set_option autoImplicit false

namespace Arche.Developments.WhatOverlaps.Claim4

open Finset Arche.Lessons.First.W9Counting

/-!
Certificate for the claim `m4` of `dev.comb.tally.exactly.what-overlaps`, stated in the solutions of
the problems "Primes, without finding one" and "Sums that become a product".
-/

/-- `S_j` for the sets `A_p` of the numbers from `1` to `120` that `p` divides, `p = 2, 3, 5, 7`:
the sum, over the sets `I` of `j` of these primes, of the size of the common part of the `A_p`. -/
def S (j : ℕ) : ℕ :=
  ∑ I ∈ powersetCard j ({2, 3, 5, 7} : Finset ℕ), #{k ∈ Icc 1 120 | ∀ p ∈ I, p ∣ k}

lemma S_eq (j : ℕ) : S j = Overlaps.level j := by
  refine sum_congr rfl fun I hI => ?_
  rw [← Overlaps.card_inside (mem_powersetCard.1 hI).1]
  congr 1
  ext k
  simp only [mem_filter, Arche.Lessons.Counting.Signs.inside, Overlaps.multiples,
    and_congr_right_iff]
  exact fun hk => ⟨fun h p hp => ⟨hk, h p hp⟩, fun h p hp => (h p hp).2⟩

open scoped Classical in
/-- `φ(n)` counts the numbers from `1` to `n` without a common divisor with `n` but `1`. -/
lemma totient (n : ℕ) :
    #{k ∈ Icc 1 n | ∀ d, d ∣ k → d ∣ n → d = 1} = n.totient := by
  rw [← Nat.filter_coprime_Ico_eq_totient n 1, add_comm 1 n]
  congr 1
  ext k
  simp only [mem_filter, mem_Icc, mem_Ico, Nat.lt_succ_iff]
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h d hk hn => ?_⟩
  · exact h _ (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
  · exact Nat.eq_one_of_dvd_coprimes h hn hk

open scoped Classical in
/-- The claim `m4`. -/
theorem certificate :
    #{k ∈ Icc 1 120 | ¬ 2 ∣ k ∧ ¬ 3 ∣ k ∧ ¬ 5 ∣ k ∧ ¬ 7 ∣ k} = 27 ∧
    S 1 = 141 ∧ S 2 = 56 ∧ S 3 = 8 ∧ S 4 = 0 ∧
    #{k ∈ Icc 1 120 | k.Prime} = 30 ∧
    (∀ n : ℕ, 2 ≤ n → (#{k ∈ Icc 1 n | ∀ d, d ∣ k → d ∣ n → d = 1} : ℚ) =
      n * ∏ p ∈ Icc 1 n with p.Prime ∧ p ∣ n, (1 - 1 / (p : ℚ))) ∧
    ¬ ∃ z : ℤ, (z : ℚ) = 120 * (1 / 2) * (2 / 3) * (4 / 5) * (6 / 7) := by
  obtain ⟨-, l1, l2, l3, l4⟩ := Overlaps.levels
  refine ⟨Overlaps.primes.1, by rw [S_eq, l1], by rw [S_eq, l2], by rw [S_eq, l3],
    by rw [S_eq, l4], Overlaps.primes.2.1, fun n hn => ?_, ?_⟩
  · have same : {p ∈ Icc 1 n | p.Prime ∧ p ∣ n} = n.primeFactors := by
      ext p
      simp only [mem_filter, mem_Icc, Nat.mem_primeFactors]
      exact ⟨fun h => ⟨h.2.1, h.2.2, by omega⟩,
        fun h => ⟨⟨h.1.one_le, Nat.le_of_dvd (by omega) h.2.1⟩, h.1, h.2.1⟩⟩
    rw [totient, Nat.totient_eq_mul_prod_factors, same]
    simp only [one_div]
  · rintro ⟨z, hz⟩
    have : (7 * z : ℚ) = 192 := by
      rw [hz]
      norm_num
    have : 7 * z = 192 := by exact_mod_cast this
    omega

end Arche.Developments.WhatOverlaps.Claim4
