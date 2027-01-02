import Mathlib
import Arche.Lessons.Primes.Elementary
import Arche.Lessons.Next.N5Primes.Distinct

/-! Splitting the product of the first primes into two parts, and adding or subtracting them. -/

namespace Arche.Lessons.Next.N5Primes.Split
open Finset Distinct

/-- `n` is the sum or the difference of the two parts of a splitting of `p_1 ⋯ p_k`. -/
def Comes (k n : ℕ) : Prop :=
  ∃ A B : ℕ, 0 < A ∧ 0 < B ∧ A * B = ∏ i ∈ Icc 1 k, pr i ∧ B < A ∧ (n = A + B ∨ n = A - B)

lemma pr_mono {i j : ℕ} (hi : 1 ≤ i) (h : i < j) : pr i < pr j :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)

/-- Every prime is some `p_i`. -/
lemma index {q : ℕ} (hq : q.Prime) : ∃ i, 1 ≤ i ∧ pr i = q :=
  ⟨Nat.count Nat.Prime q + 1, by omega, by rw [pr, Nat.add_sub_cancel, Nat.nth_count hq]⟩

/-- Step 1: `p_i` occurs exactly once in `AB`, so it does not divide both numbers. -/
lemma not_both {k i A B : ℕ} (hi : i ∈ Icc 1 k) (e : A * B = ∏ i ∈ Icc 1 k, pr i)
    (a : pr i ∣ A) (b : pr i ∣ B) : False := by
  have d : pr i * pr i ∣ pr i * ∏ j ∈ (Icc 1 k).erase i, pr j := by
    rw [mul_prod_erase _ _ hi, ← e]; exact mul_dvd_mul a b
  obtain ⟨j, hj, d⟩ := (pr_prime i).prime.exists_mem_finset_dvd
    (Nat.dvd_of_mul_dvd_mul_left (pr_prime i).pos d)
  have same := (Nat.prime_dvd_prime_iff_eq (pr_prime i) (pr_prime j)).mp d
  obtain ⟨ne, hj⟩ := mem_erase.mp hj
  rcases lt_or_gt_of_ne ne with h | h
  · exact (pr_mono (mem_Icc.mp hj).1 h).ne' same
  · exact (pr_mono (mem_Icc.mp hi).1 h).ne same

/-- Step 1. -/
lemma large {k n q : ℕ} (hn : Comes k n) (hq : q.Prime) (d : q ∣ n) : pr k < q := by
  obtain ⟨A, B, -, -, e, lt, hn⟩ := hn
  obtain ⟨i, i1, rfl⟩ := index hq
  rcases Nat.eq_zero_or_pos k with rfl | k1
  · -- there are no parts `B < A` with the product `1`
    simp at e; omega
  by_contra! le
  have ik : i ≤ k := by
    by_contra! h
    exact (pr_mono k1 h).not_ge le
  have hi := mem_Icc.mpr ⟨i1, ik⟩
  -- `p_i` divides one of the two numbers, and with the sum or the difference also the other
  have one : pr i ∣ A ∨ pr i ∣ B := (pr_prime i).dvd_mul.mp (e ▸ dvd_prod_of_mem pr hi)
  have both : pr i ∣ A ↔ pr i ∣ B := by
    rcases hn with rfl | rfl
    · exact ⟨fun a => (Nat.dvd_add_right a).mp d, fun b => (Nat.dvd_add_left b).mp d⟩
    · have s := Nat.sub_add_cancel lt.le
      exact ⟨fun a => (Nat.dvd_add_right d).mp (s.symm ▸ a : pr i ∣ (A - B) + B),
        fun b => s ▸ dvd_add d b⟩
  rcases one with a | b
  · exact not_both hi e a (both.mp a)
  · exact not_both hi e (both.mpr b) b

/-- Step 2. -/
lemma small {k n : ℕ} (hn : Comes k n) (n1 : 1 < n) (lt : n < pr (k + 1) ^ 2) : n.Prime := by
  by_contra np
  obtain ⟨d, -, dn, -, hd, sq⟩ := Primes.Elementary.leastDivisor n n1
  have b := large hn hd dn
  obtain ⟨i, i1, rfl⟩ := index hd
  have ki : k + 1 ≤ i := by
    by_contra! h
    rcases (Nat.lt_succ_iff.mp h).eq_or_lt with rfl | h
    · exact b.false
    · exact b.not_gt (pr_mono i1 h)
  have le : pr (k + 1) ≤ pr i := by
    rcases ki.eq_or_lt with h | h
    · rw [h]
    · exact (pr_mono (by omega) h).le
  exact absurd ((Nat.pow_le_pow_left le 2).trans (sq np)) lt.not_ge

/-- The product of the first four primes. -/
lemma four : ∏ i ∈ Icc 1 4, pr i = 210 := by
  obtain ⟨h1, h2, h3, h4, -, -⟩ := firstPrimes
  rw [show Icc 1 4 = ({1, 2, 3, 4} : Finset ℕ) by decide]
  simp [h1, h2, h3, h4]

/-- Step 3: the eight pairs. -/
lemma pairs (A B : ℕ) : (0 < A ∧ 0 < B ∧ A * B = 210 ∧ B < A) ↔ (A, B) ∈
    ({(210, 1), (105, 2), (70, 3), (42, 5), (35, 6), (30, 7), (21, 10), (15, 14)} :
      Finset (ℕ × ℕ)) := by
  constructor
  · rintro ⟨-, b0, e, lt⟩
    have b : B < 15 := by nlinarith
    interval_cases B <;> first
      | (exfalso; omega)
      | (obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : A = 210 ∨ A = 105 ∨ A = 70 ∨
          A = 42 ∨ A = 35 ∨ A = 30 ∨ A = 21 ∨ A = 15 := by omega
         all_goals first | (exfalso; omega) | decide)
  · intro h
    simp only [mem_insert, mem_singleton, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- Step 3: the sums. -/
lemma sums (n : ℕ) : (∃ A B : ℕ, 0 < A ∧ 0 < B ∧ A * B = 210 ∧ B < A ∧ n = A + B) ↔
    n ∈ ({29, 31, 37, 41, 47, 73, 107, 211} : Finset ℕ) := by
  constructor
  · rintro ⟨A, B, a, b, e, lt, rfl⟩
    have h := (pairs A B).mp ⟨a, b, e, lt⟩
    simp only [mem_insert, mem_singleton, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  · intro h
    simp only [mem_insert, mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [⟨15, 14, by decide⟩, ⟨21, 10, by decide⟩, ⟨30, 7, by decide⟩, ⟨35, 6, by decide⟩,
      ⟨42, 5, by decide⟩, ⟨70, 3, by decide⟩, ⟨105, 2, by decide⟩, ⟨210, 1, by decide⟩]

/-- Step 3: the differences. -/
lemma differences (n : ℕ) : (∃ A B : ℕ, 0 < A ∧ 0 < B ∧ A * B = 210 ∧ B < A ∧ n = A - B) ↔
    n ∈ ({1, 11, 23, 29, 37, 67, 103, 209} : Finset ℕ) := by
  constructor
  · rintro ⟨A, B, a, b, e, lt, rfl⟩
    have h := (pairs A B).mp ⟨a, b, e, lt⟩
    simp only [mem_insert, mem_singleton, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  · intro h
    simp only [mem_insert, mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [⟨15, 14, by decide⟩, ⟨21, 10, by decide⟩, ⟨30, 7, by decide⟩, ⟨35, 6, by decide⟩,
      ⟨42, 5, by decide⟩, ⟨70, 3, by decide⟩, ⟨105, 2, by decide⟩, ⟨210, 1, by decide⟩]

lemma comes_sum {n : ℕ} (h : n ∈ ({29, 31, 37, 41, 47, 73, 107, 211} : Finset ℕ)) :
    Comes 4 n := by
  obtain ⟨A, B, a, b, e, lt, h⟩ := (sums n).mpr h
  exact ⟨A, B, a, b, e.trans four.symm, lt, .inl h⟩

lemma comes_difference {n : ℕ} (h : n ∈ ({1, 11, 23, 29, 37, 67, 103, 209} : Finset ℕ)) :
    Comes 4 n := by
  obtain ⟨A, B, a, b, e, lt, h⟩ := (differences n).mpr h
  exact ⟨A, B, a, b, e.trans four.symm, lt, .inr h⟩

/-- Step 3: by step 2 with `p_5 = 11` the numbers between `1` and `121` are prime. -/
lemma below {n : ℕ} (hn : Comes 4 n) (n1 : 1 < n) (lt : n < 121) : n.Prime :=
  small hn n1 (by rw [firstPrimes.2.2.2.2.1]; exact lt)

/-- Step 3: the number `211`. -/
lemma last : (211 : ℕ).Prime := by
  by_contra np
  obtain ⟨d, -, dn, -, hd, sq⟩ := Primes.Elementary.leastDivisor 211 (by norm_num)
  have b := large (comes_sum (by decide)) hd dn
  rw [firstPrimes.2.2.2.1] at b
  have u : d < 17 := by have := sq np; nlinarith
  -- only `11` and `13` remain, and `211 = 11 · 19 + 2 = 13 · 16 + 3`
  obtain rfl | rfl : d = 11 ∨ d = 13 := by
    interval_cases d <;> first | exact .inl rfl | exact .inr rfl | exact absurd hd (by decide)
  · exact absurd ((Nat.dvd_add_right (c := 2) (show 11 ∣ 11 * 19 from ⟨19, rfl⟩)).mp dn) (by decide)
  · exact absurd ((Nat.dvd_add_right (c := 3) (show 13 ∣ 13 * 16 from ⟨16, rfl⟩)).mp dn) (by decide)

/-- `x.nt.spread.split.solution`. Here `pr i` is the prime `p_i`, with `p_1 = 2`. -/
theorem split :
    (∀ k A B : ℕ, 1 ≤ k → 0 < A → 0 < B → A * B = ∏ i ∈ Icc 1 k, pr i → B < A →
      -- (a)
      (∀ q : ℕ, q.Prime → (q ∣ A + B → pr k < q) ∧ (q ∣ A - B → pr k < q)) ∧
      -- (b)
      (1 < A + B → A + B < pr (k + 1) ^ 2 → (A + B).Prime) ∧
      (1 < A - B → A - B < pr (k + 1) ^ 2 → (A - B).Prime)) ∧
    -- (c)
    ∏ i ∈ Icc 1 4, pr i = 2 * 3 * 5 * 7 ∧
    (∀ n : ℕ, (∃ A B : ℕ, 0 < A ∧ 0 < B ∧ A * B = 210 ∧ B < A ∧ n = A + B) ↔
      n ∈ ({29, 31, 37, 41, 47, 73, 107, 211} : Finset ℕ)) ∧
    (∀ n : ℕ, (∃ A B : ℕ, 0 < A ∧ 0 < B ∧ A * B = 210 ∧ B < A ∧ n = A - B) ↔
      n ∈ ({1, 11, 23, 29, 37, 67, 103, 209} : Finset ℕ)) ∧
    (∀ n ∈ ({29, 31, 37, 41, 47, 73, 107, 211} : Finset ℕ), n.Prime) ∧
    (∀ n ∈ ({1, 11, 23, 29, 37, 67, 103, 209} : Finset ℕ), n.Prime ↔ n ≠ 1 ∧ n ≠ 209) ∧
    209 = 11 * 19 := by
  refine ⟨fun k A B _ a b e lt => ?_, four, sums, differences, fun n hn => ?_, fun n hn => ?_, rfl⟩
  · have s : Comes k (A + B) := ⟨A, B, a, b, e, lt, .inl rfl⟩
    have d : Comes k (A - B) := ⟨A, B, a, b, e, lt, .inr rfl⟩
    exact ⟨fun q hq => ⟨large s hq, large d hq⟩, small s, small d⟩
  · have c := comes_sum hn
    simp only [mem_insert, mem_singleton] at hn
    by_cases h : n = 211
    · exact h ▸ last
    · exact below c (by omega) (by omega)
  · have c := comes_difference hn
    simp only [mem_insert, mem_singleton] at hn
    constructor
    · rintro p
      refine ⟨p.ne_one, ?_⟩
      rintro rfl
      exact Nat.not_prime_mul (a := 11) (b := 19) (by decide) (by decide) p
    · rintro ⟨h1, h2⟩
      exact below c (by omega) (by omega)

end Arche.Lessons.Next.N5Primes.Split
