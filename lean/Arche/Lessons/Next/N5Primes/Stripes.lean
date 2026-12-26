import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Tactic
import Arche.Lessons.Primes.Legendre

/-! The large primes in the middle binomial coefficient (`nt.spread.stripes`), and the hundredth
row (`nt.spread.eg-hundred`). -/

namespace Arche.Lessons.Next.N5Primes.Stripes
open Finset Nat
open Arche.Lessons.Primes.Legendre (floors carry kummer)

/-- Legendre's formula for `(2n)! = C(2n, n) (n!)²`, with the subtracted sum on the left side. The
sum runs over the powers `p, p², …, p^K`, where `p^(K+1) > 2n`. -/
lemma legendre_middle {p : ℕ} (hp : p.Prime) (n K : ℕ) (hK : 2 * n < p ^ (K + 1)) :
    ((2 * n).choose n).factorization p + 2 * ∑ i ∈ range K, n / p ^ (i + 1) =
      ∑ i ∈ range K, 2 * n / p ^ (i + 1) := by
  have h := choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
  rw [show 2 * n - n = n by omega] at h
  have hc := (choose_pos (show n ≤ 2 * n by omega)).ne'
  apply_fun fun x : ℕ => x.factorization p at h
  simp only [Nat.factorization_mul (mul_ne_zero hc (factorial_ne_zero n)) (factorial_ne_zero n),
    Nat.factorization_mul hc (factorial_ne_zero n), add_apply,
    floors hp (2 * n) K hK, floors hp n K (by omega)] at h
  omega

/-- Step 1. Only the term of `p` itself is left. -/
lemma one_term {n p : ℕ} (hp : p.Prime) (hs : 2 * n < p ^ 2) :
    ((2 * n).choose n).factorization p + 2 * (n / p) = 2 * n / p := by
  have hK : 2 * n < p ^ (2 * n + 1 + 1) :=
    (Nat.lt_pow_self hp.one_lt).trans (Nat.pow_lt_pow_right hp.one_lt (by omega))
  have h := legendre_middle hp n (2 * n + 1) hK
  have zero : ∀ i, p ^ 2 ≤ p ^ (i + 1 + 1) := fun i =>
    Nat.pow_le_pow_right hp.pos (by omega)
  have z1 : ∀ i ∈ range (2 * n), n / p ^ (i + 1 + 1) = 0 := fun i _ =>
    Nat.div_eq_of_lt (by have := zero i; omega)
  have z2 : ∀ i ∈ range (2 * n), 2 * n / p ^ (i + 1 + 1) = 0 := fun i _ =>
    Nat.div_eq_of_lt (by have := zero i; omega)
  rw [sum_range_succ', sum_range_succ', sum_eq_zero z1, sum_eq_zero z2] at h
  simpa using h

/-- Step 2. `⌊2n/p⌋` is `2m` or `2m + 1`, where `m = ⌊n/p⌋`. -/
lemma two_values {n p : ℕ} (hp : 0 < p) : 2 * n / p = 2 * (n / p) ∨ 2 * n / p = 2 * (n / p) + 1 := by
  have l : n / p * p ≤ n := Nat.div_mul_le_self n p
  have u : n < (n / p + 1) * p := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
  have h1 : 2 * (n / p) ≤ 2 * n / p := (Nat.le_div_iff_mul_le hp).mpr (by nlinarith)
  have h2 : 2 * n / p < 2 * (n / p) + 2 := (Nat.div_lt_iff_lt_mul hp).mpr (by nlinarith)
  omega

lemma exponent {n p : ℕ} (hp : p.Prime) (hs : 2 * n < p ^ 2) :
    ((2 * n).choose n).factorization p = if Odd (2 * n / p) then 1 else 0 := by
  have h := one_term hp hs
  rcases two_values (n := n) hp.pos with e | e
  · rw [ite_eq_right (by rw [Nat.not_odd_iff_even, e]; exact even_two_mul _)]
    omega
  · rw [ite_eq_left ⟨n / p, e⟩]
    omega

/-- The bounds of Step 3: `⌊2n/p⌋ = 2k - 1` solved for `p`. -/
lemma bounds {n p k : ℕ} (hp : 0 < p) (hk : 1 ≤ k) :
    2 * n / p = 2 * k - 1 ↔ (n : ℚ) / k < p ∧ (p : ℚ) ≤ 2 * n / (2 * k - 1) := by
  have k1 : (1 : ℚ) ≤ k := by exact_mod_cast hk
  rw [Nat.div_eq_iff hp, div_lt_iff₀ (by linarith), le_div_iff₀ (by linarith)]
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
  have a : (n : ℚ) < p * ((m + 1 : ℕ) : ℚ) ↔ n < p * (m + 1) := by exact_mod_cast Iff.rfl
  have b : (p : ℚ) * (2 * ((m + 1 : ℕ) : ℚ) - 1) ≤ 2 * n ↔ p * (2 * m + 1) ≤ 2 * n := by
    rw [show (p : ℚ) * (2 * ((m + 1 : ℕ) : ℚ) - 1) = ((p * (2 * m + 1) : ℕ) : ℚ) by
      push_cast; ring]
    exact_mod_cast Iff.rfl
  rw [a, b]
  have e : (2 * m + 1) * p = p * (2 * m + 1) := mul_comm _ _
  have e' : p * (2 * m + 1) + p = 2 * (p * (m + 1)) := by ring
  constructor
  · rintro ⟨h1, h2⟩
    constructor <;> omega
  · rintro ⟨h1, h2⟩
    constructor <;> omega

/-- nt.spread.stripes.proof. The exponent of a prime `p` with `p² > 2n`, and the stripes in which
the primes that divide the middle binomial coefficient lie. -/
theorem stripes {n p : ℕ} (_hn : 1 ≤ n) (hp : p.Prime) (hs : 2 * n < p ^ 2) :
    (Odd (2 * n / p) → ((2 * n).choose n).factorization p = 1) ∧
    (Even (2 * n / p) → ((2 * n).choose n).factorization p = 0) ∧
    (p ∣ (2 * n).choose n ↔
      ∃ k : ℕ, 1 ≤ k ∧ (n : ℚ) / k < p ∧ (p : ℚ) ≤ 2 * n / (2 * k - 1)) := by
  have e := exponent hp hs
  refine ⟨fun h => by rw [e, ite_eq_left h],
    fun h => by rw [e, ite_eq_right (Nat.not_odd_iff_even.mpr h)], ?_⟩
  have hc := (choose_pos (show n ≤ 2 * n by omega)).ne'
  have odd : p ∣ (2 * n).choose n ↔ Odd (2 * n / p) := by
    rw [hp.dvd_iff_one_le_factorization hc, e]
    split_ifs with h <;> simp [h]
  rw [odd]
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨m + 1, by omega, (bounds hp.pos (by omega)).mp (by omega)⟩
  · rintro ⟨k, hk, h⟩
    have := (bounds hp.pos hk).mpr h
    exact ⟨k - 1, by omega⟩

/-- The exponents in the hundredth row, as the example finds them. -/
def expo (p : ℕ) : ℕ :=
  if p = 2 then 3 else if p = 3 then 4 else if p = 5 ∨ p = 7 then 0 else (100 / p) % 2

lemma large {p : ℕ} (hp : p.Prime) (h : 10 < p) :
    (choose 100 50).factorization p = (100 / p) % 2 := by
  have e := exponent (n := 50) hp (by nlinarith)
  rw [show 2 * 50 = 100 by norm_num] at e
  rw [e]
  split_ifs with o
  · exact (Nat.odd_iff.mp o).symm
  · exact (Nat.even_iff.mp (Nat.not_odd_iff_even.mp o)).symm

lemma small :
    (choose 100 50).factorization 2 = 3 ∧ (choose 100 50).factorization 3 = 4 ∧
    (choose 100 50).factorization 5 = 0 ∧ (choose 100 50).factorization 7 = 0 := by
  have h2 := kummer Nat.prime_two 50 50 6 (by norm_num)
  have h3 := kummer Nat.prime_three 50 50 4 (by norm_num)
  have h5 := kummer Nat.prime_five 50 50 3 (by norm_num)
  have h7 := kummer (show Nat.Prime 7 by norm_num) 50 50 3 (by norm_num)
  exact ⟨h2.trans (by decide +kernel), h3.trans (by decide +kernel),
    h5.trans (by decide +kernel), h7.trans (by decide +kernel)⟩

lemma expo_eq {p : ℕ} (hp : p.Prime) : (choose 100 50).factorization p = expo p := by
  obtain ⟨h2, h3, h5, h7⟩ := small
  by_cases h : 10 < p
  · rw [large hp h, expo, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  · have := hp.two_le
    interval_cases p
    all_goals first
      | exact h2
      | exact h3
      | exact h5
      | exact h7
      | exact absurd hp (by norm_num)

/-- nt.spread.eg-hundred. The quotients `⌊100/p⌋` on the stripes, the primes on each stripe and
their exponents, the carries for the four small primes, and the factorisation. -/
theorem hundred :
    -- the quotients
    ((∀ p ∈ Icc 51 100, 100 / p = 1) ∧ (∀ p ∈ Icc 34 50, 100 / p = 2) ∧
      (∀ p ∈ Icc 26 33, 100 / p = 3) ∧ (∀ p ∈ Icc 21 25, 100 / p = 4) ∧
      (∀ p ∈ Icc 17 20, 100 / p = 5) ∧ 100 / 13 = 7 ∧ 100 / 11 = 9) ∧
    -- the primes on the stripes
    ((Icc 51 100).filter Nat.Prime = {53, 59, 61, 67, 71, 73, 79, 83, 89, 97} ∧
      (Icc 34 50).filter Nat.Prime = {37, 41, 43, 47} ∧
      (Icc 26 33).filter Nat.Prime = {29, 31} ∧ (Icc 21 25).filter Nat.Prime = {23} ∧
      (Icc 17 20).filter Nat.Prime = {17, 19} ∧ (Icc 11 16).filter Nat.Prime = {11, 13} ∧
      (Icc 1 10).filter Nat.Prime = {2, 3, 5, 7}) ∧
    -- which of them divide
    ((∀ p ∈ ({53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 29, 31, 17, 19, 13, 11} : Finset ℕ),
        p ∣ choose 100 50) ∧
      ∀ p ∈ ({37, 41, 43, 47, 23} : Finset ℕ), ¬ p ∣ choose 100 50) ∧
    -- the digits of 50, last digit first, and the carries of 50 + 50 from the last position on
    ((Nat.digits 2 50 = [0, 1, 0, 0, 1, 1] ∧
        (List.range 6).map (fun i => carry 2 50 50 (i + 1)) = [0, 1, 0, 0, 1, 1]) ∧
      (Nat.digits 3 50 = [2, 1, 2, 1] ∧
        (List.range 4).map (fun i => carry 3 50 50 (i + 1)) = [1, 1, 1, 1]) ∧
      (Nat.digits 5 50 = [0, 0, 2] ∧
        (List.range 3).map (fun i => carry 5 50 50 (i + 1)) = [0, 0, 0]) ∧
      (Nat.digits 7 50 = [1, 0, 1] ∧
        (List.range 3).map (fun i => carry 7 50 50 (i + 1)) = [0, 0, 0]) ∧
      (choose 100 50).factorization 2 = 3 ∧ (choose 100 50).factorization 3 = 4 ∧
      (choose 100 50).factorization 5 = 0 ∧ (choose 100 50).factorization 7 = 0) ∧
    -- the number
    choose 100 50 = 2 ^ 3 * 3 ^ 4 * 11 * 13 * 17 * 19 * 29 * 31 * 53 * 59 * 61 * 67 * 71 * 73 *
      79 * 83 * 89 * 97 := by
  have hc : choose 100 50 ≠ 0 := (choose_pos (by norm_num)).ne'
  refine ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by norm_num, by norm_num⟩,
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel⟩, ⟨?_, ?_⟩,
    ⟨⟨by norm_num, by decide +kernel⟩, ⟨by norm_num, by decide +kernel⟩,
      ⟨by norm_num, by decide +kernel⟩, ⟨by norm_num, by decide +kernel⟩, small⟩, ?_⟩
  · intro p hp
    have h : p.Prime ∧ 10 < p ∧ (100 / p) % 2 = 1 := by
      revert p
      decide +kernel
    rw [h.1.dvd_iff_one_le_factorization hc, large h.1 h.2.1, h.2.2]
  · intro p hp
    have h : p.Prime ∧ 10 < p ∧ (100 / p) % 2 = 0 := by
      revert p
      decide +kernel
    rw [h.1.dvd_iff_one_le_factorization hc, large h.1 h.2.1, h.2.2]
    norm_num
  · rw [← Nat.prod_pow_factorization_choose 100 50 (by norm_num)]
    have e : ∀ p ∈ range (100 + 1), p ^ (choose 100 50).factorization p =
        if p.Prime then p ^ expo p else 1 := by
      intro p _
      split_ifs with hp
      · rw [expo_eq hp]
      · rw [Nat.factorization_eq_zero_of_not_prime _ hp, pow_zero]
    rw [prod_congr rfl e]
    decide +kernel

end Arche.Lessons.Next.N5Primes.Stripes
