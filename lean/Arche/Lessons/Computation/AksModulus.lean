import Arche.Lessons.ElementaryPrimes.Chebyshev
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.ZMod.Units
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-!
Certificate for `nt.computation.aks-modulus`: among the numbers up to `e ^ 5 + 5` there is a modulus
`r`, coprime to `n`, for which the order of `n` is greater than `e ^ 2`.
-/

namespace Arche.Lessons.Computation.AksModulus

open Finset

/-- `r` is suitable: coprime to `n`, and `n ^ i` is not `1` modulo `r` for `1 ≤ i ≤ L`. -/
def Suitable (n L r : ℕ) : Prop :=
  Nat.Coprime n r ∧ ∀ i, 1 ≤ i → i ≤ L → ¬ n ^ i ≡ 1 [MOD r]

/-- The product `Q` of the numbers `n ^ i - 1` for `1 ≤ i ≤ L`. -/
def Q (n L : ℕ) : ℕ := ∏ i ∈ Icc 1 L, (n ^ i - 1)

/-- The exponent `k` of the proof. -/
def expo (e : ℕ) : ℕ := if e = 1 then 3 else if e = 2 then 6 else 5 * e

/-- The choice of `k`: we have `B ≤ 2 ^ k`. -/
lemma bound_le (e : ℕ) (he : 1 ≤ e) : e ^ 5 + 5 ≤ 2 ^ expo e := by
  unfold expo
  split_ifs with h1 h2
  · subst h1; norm_num
  · subst h2; norm_num
  · calc e ^ 5 + 5 ≤ (e + 1) ^ 5 := by
          have : (e + 1) ^ 5 = e ^ 5 + 5 * e ^ 4 + 10 * e ^ 3 + 10 * e ^ 2 + 5 * e + 1 := by ring
          have : 1 ≤ e ^ 4 := Nat.one_le_pow _ _ he
          omega
      _ ≤ (2 ^ e) ^ 5 := Nat.pow_le_pow_left (Nat.lt_two_pow_self) 5
      _ = 2 ^ (5 * e) := by rw [← pow_mul, mul_comm]

/-- Step 1. If no `r` with `2 ≤ r ≤ B` is suitable, every `v` with `1 ≤ v ≤ B` divides
`n ^ k * Q`. -/
theorem step_one {n L B k : ℕ} (hB : B ≤ 2 ^ k)
    (none : ∀ r, 2 ≤ r → r ≤ B → ¬ Suitable n L r) {v : ℕ} (h1 : 1 ≤ v) (hv : v ≤ B) :
    v ∣ n ^ k * Q n L := by
  classical
  -- `u` has the prime factors of `v` that divide `n`, and `w` has the others
  set u := ∏ l ∈ v.primeFactors.filter (· ∣ n), l ^ v.factorization l with hu
  set w := ∏ l ∈ v.primeFactors.filter (¬ · ∣ n), l ^ v.factorization l with hw
  have huw : u * w = v := by
    rw [hu, hw, prod_filter_mul_prod_filter_not]
    exact Nat.prod_factorization_pow_eq_self (by omega)
  have coprime : Nat.Coprime n w := by
    refine Nat.Coprime.prod_right fun l hl => ?_
    rw [mem_filter] at hl
    exact Nat.Coprime.pow_right _
      ((Nat.prime_of_mem_primeFactors hl.1).coprime_iff_not_dvd.2 hl.2).symm
  have hudvd : u ∣ n ^ k := by
    refine prod_dvd_of_isRelPrime (fun a ha b hb hab => ?_) fun l hl => ?_
    · have pa := Nat.prime_of_mem_primeFactors (mem_filter.1 (mem_coe.1 ha)).1
      have pb := Nat.prime_of_mem_primeFactors (mem_filter.1 (mem_coe.1 hb)).1
      exact Nat.coprime_iff_isRelPrime.1
        (Nat.Coprime.pow _ _ ((Nat.coprime_primes pa pb).2 hab))
    · rw [mem_filter] at hl
      have pl := Nat.prime_of_mem_primeFactors hl.1
      have small : 2 ^ v.factorization l ≤ 2 ^ k :=
        calc 2 ^ v.factorization l ≤ l ^ v.factorization l := Nat.pow_le_pow_left pl.two_le _
          _ ≤ v := Nat.le_of_dvd h1 (Nat.ordProj_dvd v l)
          _ ≤ 2 ^ k := hv.trans hB
      exact (pow_dvd_pow_of_dvd hl.2 _).trans
        (pow_dvd_pow n ((Nat.pow_le_pow_iff_right one_lt_two).1 small))
  have hwdvd : w ∣ Q n L := by
    have wpos : 0 < w := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at huw; omega
    rcases Nat.lt_or_ge w 2 with h | h
    · obtain h : w = 1 := by omega
      rw [h]; exact one_dvd _
    · have hle : w ≤ B := (Nat.le_of_dvd h1 ⟨u, by rw [mul_comm, huw]⟩).trans hv
      have bad := none w h hle
      unfold Suitable at bad
      push Not at bad
      obtain ⟨i, hi1, hi2, hi⟩ := bad coprime
      have npos : 0 < n := Nat.pos_of_ne_zero fun h0 => by
        rw [h0, Nat.coprime_zero_left] at coprime; omega
      have : w ∣ n ^ i - 1 := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ npos)).1 hi.symm
      exact this.trans (dvd_prod_of_mem (fun i => n ^ i - 1) (mem_Icc.2 ⟨hi1, hi2⟩))
  rw [← huw]
  exact mul_dvd_mul hudvd hwdvd

/-- Step 2. The product is positive and less than `2 ^ (e * (k + L * (L + 1) / 2))`. -/
theorem step_two {n e L : ℕ} (k : ℕ) (hn : 2 ≤ n) (hne : n ≤ 2 ^ e) (hL : 1 ≤ L) :
    0 < n ^ k * Q n L ∧ n ^ k * Q n L < 2 ^ (e * (k + L * (L + 1) / 2)) := by
  have factor : ∀ i ∈ Icc 1 L, 0 < n ^ i - 1 := by
    intro i hi
    have := Nat.one_lt_pow (by have := (mem_Icc.1 hi).1; omega : i ≠ 0) (by omega : 1 < n)
    omega
  have npos : 0 < n ^ k := pow_pos (by omega) k
  refine ⟨Nat.mul_pos npos (prod_pos factor), ?_⟩
  have gauss : ∑ i ∈ Icc 1 L, i = L * (L + 1) / 2 := by
    have h := Finset.sum_range_id (L + 1)
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)] at h
    rw [show Icc 1 L = Ico 1 (L + 1) from rfl]
    simpa [mul_comm] using h
  have less : Q n L < n ^ (L * (L + 1) / 2) := by
    rw [← gauss, ← prod_pow_eq_pow_sum]
    refine prod_lt_prod_of_nonempty₀ factor (fun i hi => ?_) ⟨1, mem_Icc.2 ⟨le_rfl, hL⟩⟩
    have := factor i hi
    omega
  calc n ^ k * Q n L < n ^ k * n ^ (L * (L + 1) / 2) := Nat.mul_lt_mul_of_pos_left less npos
    _ = n ^ (k + L * (L + 1) / 2) := (pow_add _ _ _).symm
    _ ≤ (2 ^ e) ^ (k + L * (L + 1) / 2) := Nat.pow_le_pow_left hne _
    _ = _ := (pow_mul _ _ _).symm

/-- Step 3. The exponents: `e * (k + L * (L + 1) / 2) ≤ B - 2` with `L = e ^ 2`, `B = e ^ 5 + 5`. -/
theorem step_three (e : ℕ) (he : 1 ≤ e) :
    e * (expo e + e ^ 2 * (e ^ 2 + 1) / 2) ≤ e ^ 5 + 5 - 2 := by
  unfold expo
  split_ifs with h1 h2
  · subst h1; norm_num
  · subst h2; norm_num
  · have h3 : 3 ≤ e := by omega
    have half : 2 * (e ^ 2 * (e ^ 2 + 1) / 2) = e ^ 2 * (e ^ 2 + 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_succ_self _).two_dvd
    have left : 2 * (e * (5 * e + e ^ 2 * (e ^ 2 + 1) / 2)) = 10 * e ^ 2 + e ^ 5 + e ^ 3 := by
      calc _ = 10 * e ^ 2 + e * (2 * (e ^ 2 * (e ^ 2 + 1) / 2)) := by ring
        _ = _ := by rw [half]; ring
    have a1 : 27 * e ^ 2 ≤ e ^ 5 := by
      calc 27 * e ^ 2 = 3 ^ 3 * e ^ 2 := by norm_num
        _ ≤ e ^ 3 * e ^ 2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h3 3)
        _ = e ^ 5 := by ring
    have a2 : 9 * e ^ 3 ≤ e ^ 5 := by
      calc 9 * e ^ 3 = 3 ^ 2 * e ^ 3 := by norm_num
        _ ≤ e ^ 2 * e ^ 3 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h3 2)
        _ = e ^ 5 := by ring
    omega

/-- Step 4. There is a suitable `r` with `2 ≤ r ≤ e ^ 5 + 5`. -/
theorem step_four {n e : ℕ} (hn : 2 ≤ n) (he : 1 ≤ e) (hne : n ≤ 2 ^ e) :
    ∃ r, 2 ≤ r ∧ r ≤ e ^ 5 + 5 ∧ Suitable n (e ^ 2) r := by
  by_contra none
  push Not at none
  have all : (Icc 1 (e ^ 5 + 5)).lcm id ∣ n ^ expo e * Q n (e ^ 2) :=
    Finset.lcm_dvd fun v hv =>
      step_one (bound_le e he) none (mem_Icc.1 hv).1 (mem_Icc.1 hv).2
  obtain ⟨pos, small⟩ := step_two (expo e) hn hne (Nat.one_le_pow 2 e he)
  have bound : 2 ^ (e ^ 5 + 5 - 2) ≤ (Icc 1 (e ^ 5 + 5)).lcm id := by
    have h := (ElementaryPrimes.Chebyshev.chebyshev (e ^ 5 + 5) (by omega)).2.1.1
    rw [show ((e ^ 5 + 5 : ℕ) : ℤ) - 2 = ((e ^ 5 + 5 - 2 : ℕ) : ℤ) by omega, zpow_natCast] at h
    exact_mod_cast h
  have large := bound.trans (Nat.le_of_dvd pos all)
  have := Nat.pow_le_pow_right two_pos (step_three e he)
  omega

/-- For `r ≥ 1` coprime to `n`, the two ways to say that the order is greater than `L` agree. -/
lemma order_iff {n L r : ℕ} (hr : 1 ≤ r) (hc : Nat.Coprime n r) :
    L < orderOf (n : ZMod r) ↔ ∀ i, 1 ≤ i → i ≤ L → ¬ n ^ i ≡ 1 [MOD r] := by
  have : NeZero r := ⟨by omega⟩
  have one_iff : ∀ i, n ^ i ≡ 1 [MOD r] ↔ (n : ZMod r) ^ i = 1 := by
    intro i
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    rfl
  constructor
  · intro h i h1 hi hone
    have := orderOf_le_of_pow_eq_one h1 ((one_iff i).1 hone)
    omega
  · intro h
    by_contra hle
    have pos : 0 < orderOf (n : ZMod r) := by
      rw [← ZMod.coe_unitOfCoprime n hc, orderOf_units]
      exact orderOf_pos _
    exact h _ pos (by omega) ((one_iff _).2 (pow_orderOf_eq_one _))

/-- `nt.computation.aks-modulus.proof`. The order is the order of the class of `n` in `ZMod r`; the
last clause is the explanation that the statement gives. -/
theorem aks_modulus (n e : ℕ) (hn : 2 ≤ n) (he : 1 ≤ e) (hne : n ≤ 2 ^ e) :
    ∃ r, 2 ≤ r ∧ r ≤ e ^ 5 + 5 ∧ Nat.gcd n r = 1 ∧ e ^ 2 < orderOf (n : ZMod r) ∧
      ∀ i, 1 ≤ i → i ≤ e ^ 2 → ¬ n ^ i ≡ 1 [MOD r] := by
  obtain ⟨r, h2, hB, hc, hi⟩ := step_four hn he hne
  exact ⟨r, h2, hB, hc, (order_iff (by omega) hc).2 hi, hi⟩

end Arche.Lessons.Computation.AksModulus
