import Mathlib
import Arche.Lessons.Primes.Bertrand

/-! Sums of different primes. -/

namespace Arche.Lessons.Next.N5Primes.Distinct
open Finset

/-- `n` is a sum of different primes; one summand is allowed, no summand is not. -/
def IsSum (n : ℕ) : Prop := ∃ s : Finset ℕ, s.Nonempty ∧ (∀ q ∈ s, q.Prime) ∧ ∑ q ∈ s, q = n

/-- The prime `p_k`, where `p_1 = 2`. -/
noncomputable def pr (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)

/-- `n` is a sum of different primes among `p_1, …, p_k`. -/
def Among (k n : ℕ) : Prop :=
  ∃ s : Finset ℕ, s.Nonempty ∧ (∀ q ∈ s, ∃ i, 1 ≤ i ∧ i ≤ k ∧ q = pr i) ∧ ∑ q ∈ s, q = n

lemma pr_prime (k : ℕ) : (pr k).Prime := Nat.prime_nth_prime _

lemma Among.isSum {k n : ℕ} (h : Among k n) : IsSum n := by
  obtain ⟨s, ne, hs, e⟩ := h
  refine ⟨s, ne, fun q hq => ?_, e⟩
  obtain ⟨i, -, -, rfl⟩ := hs q hq
  exact pr_prime i

/-- The first six primes. -/
lemma firstPrimes : pr 1 = 2 ∧ pr 2 = 3 ∧ pr 3 = 5 ∧ pr 4 = 7 ∧ pr 5 = 11 ∧ pr 6 = 13 := by
  have key (k q : ℕ) (hq : q.Prime) (h : Nat.count Nat.Prime q = k - 1) : pr k = q := by
    rw [pr, ← h, Nat.nth_count hq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact key _ _ (by norm_num) (by decide)

/-- Step 1: the sums that use only `2, 3, 5`. -/
lemma sums235 : ((({2, 3, 5} : Finset ℕ).powerset.filter (·.Nonempty)).image fun s => ∑ q ∈ s, q)
    = {2, 3, 5, 7, 8, 10} := by decide

/-- Step 1: `1, 4, 6` are not possible. -/
lemma impossible {n : ℕ} (hn : n = 1 ∨ n = 4 ∨ n = 6) : ¬ IsSum n := by
  rintro ⟨s, ne, hs, e⟩
  -- Any other prime is larger than `6`.
  have sub : s ⊆ {2, 3, 5} := fun q hq => by
    have le : q ≤ 6 := (single_le_sum (f := fun q => q) (fun _ _ => Nat.zero_le _) hq).trans (by omega)
    have := hs q hq
    interval_cases q <;> revert this <;> decide
  have : n ∈ ({2, 3, 5, 7, 8, 10} : Finset ℕ) := by
    rw [← sums235]
    exact mem_image.mpr ⟨s, mem_filter.mpr ⟨mem_powerset.mpr sub, ne⟩, e⟩
  rcases hn with rfl | rfl | rfl <;> revert this <;> decide

/-- A set of primes among the first five. -/
lemma among5 (s : Finset ℕ) (ne : s.Nonempty) (h : s ⊆ {2, 3, 5, 7, 11}) :
    Among 5 (∑ q ∈ s, q) := by
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := firstPrimes
  refine ⟨s, ne, fun q hq => ?_, rfl⟩
  have := h hq
  simp only [mem_insert, mem_singleton] at this
  rcases this with rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, by omega, by omega, h1.symm⟩
  · exact ⟨2, by omega, by omega, h2.symm⟩
  · exact ⟨3, by omega, by omega, h3.symm⟩
  · exact ⟨4, by omega, by omega, h4.symm⟩
  · exact ⟨5, by omega, by omega, h5.symm⟩

/-- Step 1: `2, 3, 5` and the numbers from `7` to `19`. -/
lemma possible {n : ℕ} (hn : n = 2 ∨ n = 3 ∨ n = 5 ∨ 7 ≤ n ∧ n ≤ 19) : Among 5 n := by
  have : n ∈ ({2, 3, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19} : Finset ℕ) := by
    simp only [mem_insert, mem_singleton]; omega
  simp only [mem_insert, mem_singleton] at this
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl
  · exact among5 {2} (by decide) (by decide)
  · exact among5 {3} (by decide) (by decide)
  · exact among5 {5} (by decide) (by decide)
  · exact among5 {7} (by decide) (by decide)
  · exact among5 {3, 5} (by decide) (by decide)
  · exact among5 {2, 7} (by decide) (by decide)
  · exact among5 {3, 7} (by decide) (by decide)
  · exact among5 {11} (by decide) (by decide)
  · exact among5 {5, 7} (by decide) (by decide)
  · exact among5 {2, 11} (by decide) (by decide)
  · exact among5 {3, 11} (by decide) (by decide)
  · exact among5 {3, 5, 7} (by decide) (by decide)
  · exact among5 {5, 11} (by decide) (by decide)
  · exact among5 {2, 3, 5, 7} (by decide) (by decide)
  · exact among5 {7, 11} (by decide) (by decide)
  · exact among5 {3, 5, 11} (by decide) (by decide)

/-- Step 2: the interval grows by the next prime. -/
lemma grow {k s : ℕ} (hk : 5 ≤ k) (hs : pr (k + 1) ≤ s)
    (h : ∀ n, 7 ≤ n → n ≤ 6 + s → Among k n) :
    ∀ n, 7 ≤ n → n ≤ 6 + s + pr (k + 1) → Among (k + 1) n := by
  intro n h7 hn
  by_cases old : n ≤ 6 + s
  · obtain ⟨t, ne, ht, e⟩ := h n h7 old
    exact ⟨t, ne, fun q hq => let ⟨i, a, b, c⟩ := ht q hq; ⟨i, a, by omega, c⟩, e⟩
  · -- Here `7 + p_{k+1} ≤ 7 + s ≤ n`, so `n - p_{k+1}` is one of the old numbers.
    obtain ⟨t, ne, ht, e⟩ := h (n - pr (k + 1)) (by omega) (by omega)
    have new : pr (k + 1) ∉ t := fun c => by
      obtain ⟨i, a, b, c⟩ := ht _ c
      have := Nat.nth_injective Nat.infinite_setOfPred_prime c
      omega
    refine ⟨insert (pr (k + 1)) t, insert_nonempty _ _, fun q hq => ?_, ?_⟩
    · rcases mem_insert.mp hq with rfl | hq
      · exact ⟨k + 1, by omega, le_rfl, rfl⟩
      · obtain ⟨i, a, b, c⟩ := ht q hq
        exact ⟨i, a, by omega, c⟩
    · rw [sum_insert new, e]
      omega

/-- Bertrand's postulate for consecutive primes. -/
lemma next {k : ℕ} (hk : 1 ≤ k) : pr (k + 1) ≤ 2 * pr k := by
  obtain ⟨q, hq, lt, le⟩ := Primes.Bertrand.bertrand (pr k) (pr_prime k).one_le
  by_contra c
  have : q < Nat.nth Nat.Prime (k - 1 + 1) := by
    rw [Nat.sub_add_cancel hk]
    exact le.trans_lt (not_le.mp c)
  exact (Nat.le_nth_of_lt_nth_succ this hq).not_gt lt

/-- Step 3: after `j` applications of the second step. -/
lemma repeated (j : ℕ) : ∃ s, 13 + j ≤ s ∧ pr (5 + j + 1) ≤ s ∧
    ∀ n, 7 ≤ n → n ≤ 6 + s → Among (5 + j) n := by
  induction j with
  | zero =>
    exact ⟨13, le_rfl, firstPrimes.2.2.2.2.2.le, fun n a b => possible (by omega)⟩
  | succ j ih =>
    obtain ⟨s, big, hs, h⟩ := ih
    have pos := (pr_prime (5 + j + 1)).pos
    have bert := next (k := 5 + j + 1) (by omega)
    exact ⟨s + pr (5 + j + 1), by omega, bert.trans (by omega),
      fun n a b => grow (by omega) hs h n a (by omega)⟩

/-- Step 3. -/
lemma fromSeven {n : ℕ} (hn : 7 ≤ n) : IsSum n := by
  obtain ⟨s, big, -, h⟩ := repeated n
  exact (h n hn (by omega)).isSum

/-- x.nt.spread.distinct.solution: in both parts the numbers are `1, 4, 6`. -/
theorem distinct :
    (∀ n, 1 ≤ n → n ≤ 12 → (¬ IsSum n ↔ n = 1 ∨ n = 4 ∨ n = 6)) ∧
    ∀ n, 1 ≤ n → (¬ IsSum n ↔ n = 1 ∨ n = 4 ∨ n = 6) := by
  have b (n : ℕ) (h1 : 1 ≤ n) : ¬ IsSum n ↔ n = 1 ∨ n = 4 ∨ n = 6 := by
    refine ⟨fun h => ?_, impossible⟩
    by_contra c
    by_cases h7 : 7 ≤ n
    · exact h (fromSeven h7)
    · exact h (possible (by omega)).isSum
  exact ⟨fun n h _ => b n h, b⟩

end Arche.Lessons.Next.N5Primes.Distinct
