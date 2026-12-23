import Mathlib
import Arche.Lessons.Primes.Legendre
namespace Arche.Lessons.Primes.CentralBinomial
open Nat Finset Legendre

lemma upperHalf (m : ℕ) :
    (∏ p ∈ Ico (m+1+1) (2*m+1+1) with p.Prime, p) ≤ 4^m := by
  have hc : m ≤ 2*m+1 := by omega
  have hdiv : (∏ p ∈ Ico (m+1+1) (2*m+1+1) with p.Prime, p) ∣
      (2*m+1).choose m := by
    refine prod_primes_dvd _ (fun p h => (mem_filter.mp h).2.prime) ?_
    intro p h
    obtain ⟨hi,hp⟩ := mem_filter.mp h
    obtain ⟨hl,hu⟩ := mem_Ico.mp hi
    have hd := hp.dvd_factorial.mpr (show p ≤ 2*m+1 by omega)
    rw [← choose_mul_factorial_mul_factorial hc] at hd
    exact (hp.dvd_mul.mp ((hp.dvd_mul.mp hd).resolve_right
      (mt hp.dvd_factorial.mp (by omega)))).resolve_right (mt hp.dvd_factorial.mp (by omega))
  apply le_trans (Nat.le_of_dvd (choose_pos hc) hdiv)
  have hs : ({m,m+1} : Finset ℕ) ⊆ range (2*m+1+1) := by
    intro i hi
    simp at hi ⊢
    omega
  have h := sum_le_sum_of_subset_of_nonneg (f := (2*m+1).choose) hs
    (fun _ _ _ => Nat.zero_le _)
  have he := choose_symm hc
  rw [show 2*m+1-m = m+1 by omega] at he
  rw [sum_pair (by omega : m ≠ m+1), he, sum_range_choose, pow_succ, pow_mul] at h
  norm_num at h
  omega

/-- nt.primes.chebyshev-upper.proof -/
theorem chebyshev (n : ℕ) : primorial n ≤ 4^n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n ≤ 2
    · interval_cases n <;> decide
    rcases Nat.even_or_odd n with he | ⟨m,hm⟩
    · obtain ⟨j,rfl⟩ : ∃ j, n = j+1 := ⟨n-1, by omega⟩
      rw [primorial_succ (by omega) (by rw [Nat.even_add_one] at he; exact Nat.not_even_iff_odd.mp he)]
      exact (ih j (by omega)).trans (Nat.pow_le_pow_right (by decide) (by omega))
    · subst n
      have hi := ih (m+1) (by omega)
      rw [show 2*m+1 = m+1+m by omega, primorial_add, pow_add]
      apply Nat.mul_le_mul hi
      rw [show m+1+m = 2*m+1 by omega]
      exact upperHalf m

lemma lower (n : ℕ) (hn : 1 ≤ n) : 4^n ≤ 2*n * (2*n).choose n := by
  have up : ∀ k ≤ n, (2*n).choose k ≤ (2*n).choose n := by
    intro k hk
    induction hk using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ k hk ih =>
      apply le_trans _ ih
      apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos k)
      rw [choose_succ_right_eq]
      exact Nat.mul_le_mul_left _ (by omega)
  have peak (k : ℕ) (hk : k ≤ 2*n) : (2*n).choose k ≤ (2*n).choose n := by
    by_cases h : k ≤ n
    · exact up k h
    rw [← choose_symm hk]
    exact up _ (by omega)
  have ends := up 1 hn
  rw [choose_one_right] at ends
  have inner := sum_le_sum (s := range (2*n-1))
    (fun i hi => peak (i+1) (by have := mem_range.mp hi; omega))
  rw [sum_const, card_range, smul_eq_mul] at inner
  have total := sum_range_choose (2*n)
  rw [sum_range_succ, choose_self, show 2*n = (2*n-1)+1 by omega] at total
  rw [sum_range_succ', choose_zero_right] at total
  rw [show 2*n-1+1 = 2*n by omega, pow_mul] at total
  rw [Nat.sub_mul, one_mul] at inner
  have := Nat.le_mul_of_pos_left ((2*n).choose n) (show 0 < 2*n by omega)
  norm_num at total
  omega

def term (p n i : ℕ) := (2*n)/p^(i+1) - 2*(n/p^(i+1))

lemma terms {p : ℕ} (hp : p.Prime) (n k : ℕ) (hk : 2*n < p^(k+1)) :
    ((2*n).choose n).factorization p = ∑ i ∈ range k, term p n i := by
  rw [two_mul, kummer hp n n k (by omega)]
  apply sum_congr rfl
  intro i _
  unfold term
  rw [two_mul, position hp.pos n n]
  omega

lemma binary {p : ℕ} (hp : p.Prime) (n i : ℕ) : term p n i ≤ 1 := by
  unfold term
  rw [two_mul, Nat.add_div (pow_pos hp.pos _)]
  split <;> omega

/-- nt.primes.central-binomial.proof -/
theorem central {n p : ℕ} (hn : 1 ≤ n) (hp : p.Prime) :
    let e := ((2*n).choose n).factorization p
    4^n ≤ 2*n * (2*n).choose n ∧ p^e ≤ 2*n ∧ (2*n < p^2 → e ≤ 1) ∧
    (3 ≤ n → 2*n < 3*p → p ≤ n → e = 0) := by
  refine ⟨lower n hn, ?_⟩
  let r := Nat.log p (2*n)
  have hpos : 2*n ≠ 0 := by omega
  have hcut : 2*n < p^(r+1) := (Nat.log_lt_iff_lt_pow hp.one_lt hpos).mp (Nat.lt_succ_self _)
  have bound : ((2*n).choose n).factorization p ≤ r := by
    rw [terms hp n r hcut]
    simpa using sum_le_sum (s := range r) (fun i _ => binary hp n i)
  refine ⟨(Nat.pow_le_pow_right hp.pos bound).trans (Nat.pow_log_le_self p hpos), ?_, ?_⟩
  · intro h
    exact bound.trans (Nat.le_of_lt_succ ((Nat.log_lt_iff_lt_pow hp.one_lt hpos).mpr h))
  · intro h3 h hp'
    have hsq : 2*n < p^2 := by nlinarith [show 3 ≤ p by omega]
    have h1 : n/p = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    have h2 : (2*n)/p = 2 := Nat.div_eq_of_lt_le (by omega) (by omega)
    rw [terms hp n 1 hsq]
    simp [term, h1, h2]

end Arche.Lessons.Primes.CentralBinomial
