import Arche.Lessons.Galois.Polygons

/-! Which regular polygons can be constructed: the condition on the totient, made explicit. -/

namespace Arche.Lessons.Constructions.FermatPrimes

open Arche.Lessons.Galois.Polygons

/-- Step 1. If `2^m + 1` is a prime, then `m` is a power of 2. -/
lemma exponent {m : ℕ} (hm : 1 ≤ m) (hp : (2^m + 1).Prime) : ∃ k, m = 2^k := by
  obtain ⟨k, u, odd, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : m ≠ 0)
  refine ⟨k, ?_⟩
  by_contra ne
  have u1 : 1 < u := by
    obtain ⟨w, rfl⟩ := odd
    rcases w with _ | w
    · simp at ne
    · omega
  have vpos : 0 < 2^k := by positivity
  have d : 2^(2^k) + 1 ∣ 2^(2^k * u) + 1 := by
    have := Odd.nat_add_dvd_pow_add_pow (2^(2^k)) 1 odd
    rwa [one_pow, ← pow_mul] at this
  have lt : 2^(2^k) < 2^(2^k * u) := Nat.pow_lt_pow_right (by decide) (by nlinarith)
  have pos : 0 < 2^(2^k) := by positivity
  obtain h | h := (Nat.dvd_prime hp).mp d <;> omega

/-- A prime of the form `2^(2^k) + 1`. -/
def Fermat (p : ℕ) : Prop := p.Prime ∧ ∃ k : ℕ, p = 2^(2^k) + 1

lemma Fermat.odd {p : ℕ} (h : Fermat p) : p ≠ 2 := by
  obtain ⟨_, k, rfl⟩ := h
  have : 2^1 ≤ 2^(2^k) := Nat.pow_le_pow_right (by decide) Nat.one_le_two_pow
  omega

/-- Step 2, from the totient to the form of one odd prime factor and of its exponent. -/
lemma factor {n j p : ℕ} (hn : n ≠ 0) (h : n.totient = 2^j) (hp : p.Prime) (d : p ∣ n)
    (ne : p ≠ 2) : n.factorization p = 1 ∧ Fermat p := by
  have e : 0 < n.factorization p := hp.factorization_pos_of_dvd hn d
  have split : (p^n.factorization p).totient * (n / p^n.factorization p).totient = 2^j := by
    rw [← h, ← Nat.totient_mul, Nat.ordProj_mul_ordCompl_eq_self]
    exact (Nat.coprime_ordCompl hp hn).pow_left _
  rw [Nat.totient_prime_pow hp e] at split
  have d1 : p^(n.factorization p - 1) ∣ 2^j := by
    rw [← split, mul_assoc]; exact dvd_mul_right _ _
  have d2 : p - 1 ∣ 2^j := by
    rw [← split, mul_right_comm]; exact dvd_mul_left _ _
  constructor
  · by_contra e1
    have : p ∣ 2^j := (dvd_pow_self p (by omega)).trans d1
    exact ne ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow this))
  · obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp d2
    have two := hp.two_le
    have eq : p = 2^m + 1 := by omega
    have m1 : 1 ≤ m := by
      by_contra! m0
      obtain rfl : m = 0 := by omega
      omega
    obtain ⟨k, rfl⟩ := exponent m1 (eq ▸ hp)
    exact ⟨hp, k, eq⟩

/-- Step 2, the totient of a product of different Fermat primes. -/
lemma product (S : Finset ℕ) (hS : ∀ p ∈ S, Fermat p) : ∃ j, (∏ p ∈ S, p).totient = 2^j := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert p S fresh ih =>
    obtain ⟨j, hj⟩ := ih fun q hq => hS q (Finset.mem_insert_of_mem hq)
    obtain ⟨hp, k, hk⟩ := hS p (Finset.mem_insert_self p S)
    have cop : p.Coprime (∏ q ∈ S, q) := Nat.Coprime.prod_right fun q hq =>
      (Nat.coprime_primes hp (hS q (Finset.mem_insert_of_mem hq)).1).mpr
        fun e => fresh (e ▸ hq)
    refine ⟨2^k + j, ?_⟩
    rw [Finset.prod_insert fresh, Nat.totient_mul cop, hj, Nat.totient_prime hp, hk,
      Nat.add_sub_cancel, pow_add]

/-- Step 2. When the totient is a power of 2. -/
lemma totient_power {n : ℕ} (hn : n ≠ 0) : (∃ j, n.totient = 2^j) ↔
    ∃ (a : ℕ) (S : Finset ℕ), (∀ p ∈ S, Fermat p) ∧ n = 2^a * ∏ p ∈ S, p := by
  constructor
  · rintro ⟨j, h⟩
    have key (p : ℕ) (hp : p ∈ n.primeFactors.erase 2) := by
      obtain ⟨ne, hp⟩ := Finset.mem_erase.mp hp
      exact factor hn h (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp) ne
    refine ⟨n.factorization 2, n.primeFactors.erase 2, fun p hp => (key p hp).2, ?_⟩
    have all : ∏ p ∈ n.primeFactors, p^n.factorization p = n := by
      simpa [Finsupp.prod] using Nat.prod_factorization_pow_eq_self hn
    have rest : ∏ p ∈ n.primeFactors.erase 2, p^n.factorization p =
        ∏ p ∈ n.primeFactors.erase 2, p :=
      Finset.prod_congr rfl fun p hp => by rw [(key p hp).1, pow_one]
    rw [← rest]
    by_cases two : 2 ∈ n.primeFactors
    · rw [Finset.mul_prod_erase _ (fun p => p^n.factorization p) two, all]
    · rw [Finset.erase_eq_of_notMem two, all, Finsupp.notMem_support_iff.mp
        (by rwa [Nat.support_factorization]), pow_zero, one_mul]
  · rintro ⟨a, S, hS, rfl⟩
    obtain ⟨j, hj⟩ := product S hS
    have cop : (2^a).Coprime (∏ p ∈ S, p) := Nat.Coprime.pow_left _ (Nat.Coprime.prod_right
      fun p hp => (Nat.coprime_primes Nat.prime_two (hS p hp).1).mpr (hS p hp).odd.symm)
    rw [Nat.totient_mul cop, hj]
    rcases a with _ | a
    · exact ⟨j, by simp⟩
    · refine ⟨a + j, ?_⟩
      rw [Nat.totient_prime_pow Nat.prime_two (Nat.succ_pos a), pow_add]
      simp

/-- geo.constructions.gauss-wantzel.proof. The polygon with `n` sides can be constructed exactly for
`n = 2^a p₁ ⋯ p_r` with different Fermat primes, the five known primes, and the divisor 641. -/
theorem gaussWantzel :
    (∀ n : ℕ, 3 ≤ n → (InRealTower (Real.cos (2 * Real.pi / n)) ↔
      ∃ (a : ℕ) (S : Finset ℕ), (∀ p ∈ S, p.Prime ∧ ∃ k : ℕ, p = 2^(2^k) + 1) ∧
        n = 2^a * ∏ p ∈ S, p)) ∧
    ((2^(2^0) + 1 = 3 ∧ 2^(2^1) + 1 = 5 ∧ 2^(2^2) + 1 = 17 ∧ 2^(2^3) + 1 = 257 ∧
        2^(2^4) + 1 = 65537) ∧
      Nat.Prime 3 ∧ Nat.Prime 5 ∧ Nat.Prime 17 ∧ Nat.Prime 257 ∧ Nat.Prime 65537) ∧
    641 ∣ 2^(2^5) + 1 := by
  refine ⟨fun n hn => ?_, ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num⟩, by norm_num⟩
  rw [polygons n hn]
  exact totient_power (by omega)

end Arche.Lessons.Constructions.FermatPrimes
