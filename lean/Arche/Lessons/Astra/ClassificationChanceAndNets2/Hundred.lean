import Arche.Lessons.Astra.ClassificationOrdersToAndCounting1.Cyclic
import Arche.Developments.SylowOrderPqHowManyGroups.Check04

namespace Arche.Lessons.Astra.ClassificationChanceAndNets2.Hundred

open Arche.Lessons.Astra.ClassificationOrdersToAndCounting1
open Arche.Developments.SylowOrderPqHowManyGroups.Check04

universe u

def primes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]

def composites : List ℕ := [15, 33, 35, 51, 65, 69, 77, 85, 87, 91, 95]

def orders : List ℕ :=
  [1, 2, 3, 5, 7, 11, 13, 15, 17, 19, 23, 29, 31, 33, 35, 37, 41, 43, 47, 51, 53, 59, 61, 65,
    67, 69, 71, 73, 77, 79, 83, 85, 87, 89, 91, 95, 97]

def secondPrimes (p : ℕ) : List ℕ :=
  (List.range' (p + 1) (100 / p - p)).filter (fun q => decide (q.Prime ∧ ¬ p ∣ q - 1))

theorem second_prime_iff {p q : ℕ} (hp : 0 < p) :
    q ∈ secondPrimes p ↔ p < q ∧ p * q ≤ 100 ∧ q.Prime ∧ ¬ p ∣ q - 1 := by
  simp only [secondPrimes, List.mem_filter, List.mem_range'_1, decide_eq_true_eq]
  rw [Nat.mul_comm p q, ← Nat.le_div_iff_mul_le hp]
  constructor
  · rintro ⟨⟨lower, upper⟩, hq⟩
    exact ⟨by omega, by omega, hq⟩
  · rintro ⟨lower, upper, hq⟩
    exact ⟨⟨by omega, by omega⟩, hq⟩

theorem second_prime_lists :
    secondPrimes 3 = [5, 11, 17, 23, 29] ∧
    secondPrimes 5 = [7, 13, 17, 19] ∧ secondPrimes 7 = [11, 13] := by
  decide +kernel

theorem composite_orders :
    (orders.filter fun n => decide (n ≠ 1 ∧ ¬ n.Prime)) = composites ∧
    ((secondPrimes 3).map (3 * ·) ++ (secondPrimes 5).map (5 * ·) ++
      (secondPrimes 7).map (7 * ·)).toFinset = composites.toFinset := by
  decide +kernel

theorem two_divides_predecessor {q : ℕ} (hq : q.Prime) (hne : q ≠ 2) : 2 ∣ q - 1 := by
  obtain ⟨k, hk⟩ := hq.odd_of_ne_two hne
  exact ⟨k, by omega⟩

theorem large_pair {p q : ℕ} (hp : 11 ≤ p) (pq : p < q) (hq : q.Prime) :
    143 ≤ p * q := by
  have large : 13 ≤ q := by
    by_contra! less
    have eq : q = 12 := by omega
    subst q
    norm_num at hq
  calc
    143 = 11 * 13 := rfl
    _ ≤ p * q := Nat.mul_le_mul hp large

theorem least_three_odd {p q r : ℕ} (hp : p.Prime) (po : Odd p) (qo : Odd q) (ro : Odd r)
    (pq : p < q) (qr : q < r) : 105 ≤ p * q * r := by
  have p3 : 3 ≤ p := by
    have := hp.two_le
    obtain ⟨_, he⟩ := po
    omega
  have q5 : 5 ≤ q := by
    obtain ⟨_, he⟩ := qo
    omega
  have r7 : 7 ≤ r := by
    obtain ⟨_, he⟩ := ro
    omega
  calc
    105 = 3 * 5 * 7 := rfl
    _ ≤ p * q * r := Nat.mul_le_mul (Nat.mul_le_mul p3 q5) r7

set_option maxRecDepth 8192 in
theorem complete_list :
    (List.range' 1 100).filter (fun n => decide (n.Coprime n.totient)) = orders := by
  decide +kernel

theorem complete_primes : (List.range' 1 100).filter (fun n => decide n.Prime) = primes := by
  decide +kernel

theorem counts : orders.length = 37 ∧ primes.length = 25 ∧ composites.length = 11 := by decide +kernel

private theorem list_criterion {n : ℕ} (hn : 1 ≤ n) (top : n ≤ 100) :
    n ∈ orders ↔ n.Coprime n.totient := by
  rw [← complete_list, List.mem_filter]
  have range : n ∈ List.range' 1 100 := by
    rw [List.mem_range'_1]
    omega
  simp [range]

private theorem unique_criterion {n : ℕ} (hn : 1 ≤ n) : OnlyOne n ↔ n.Coprime n.totient := by
  refine ⟨?_, one (by omega)⟩
  intro unique
  apply (Cyclic.minimal.{0} n hn).1.mp
  intro G _ size
  have : NeZero n := ⟨by omega⟩
  obtain ⟨e⟩ := unique (Multiplicative (ZMod n)) G (by simp) size
  exact isCyclic_of_surjective e e.surjective

theorem example_claims :
    (∀ n : ℕ, 1 ≤ n → n ≤ 100 →
      (OnlyOne n ↔ n ∈ orders) ∧
      ((∀ (G : Type) [Group G], Nat.card G = n → IsCyclic G) ↔ n ∈ orders) ∧
      (∀ (G : Type u) [Group G], n ∈ orders → Nat.card G = n → IsCyclic G) ∧
      (n ∈ orders ↔ Squarefree n ∧
        ∀ p q : ℕ, p.Prime → q.Prime → p ∣ n → q ∣ n → ¬ p ∣ q - 1)) ∧
    (List.range' 1 100).filter (fun n => decide n.Prime) = primes ∧
    secondPrimes 3 = [5, 11, 17, 23, 29] ∧ secondPrimes 5 = [7, 13, 17, 19] ∧
    secondPrimes 7 = [11, 13] ∧
    (orders.filter fun n => decide (n ≠ 1 ∧ ¬ n.Prime)) = composites ∧
    ((secondPrimes 3).map (3 * ·) ++ (secondPrimes 5).map (5 * ·) ++
      (secondPrimes 7).map (7 * ·)).toFinset = composites.toFinset ∧
    orders.length = 37 ∧ primes.length = 25 ∧ composites.length = 11 := by
  refine ⟨?_, complete_primes, second_prime_lists.1, second_prime_lists.2.1, second_prime_lists.2.2,
    composite_orders.1, composite_orders.2, counts⟩
  intro n hn top
  have membership := list_criterion hn top
  exact ⟨(unique_criterion hn).trans membership.symm,
    (Cyclic.minimal.{0} n hn).1.trans membership.symm,
    fun G _ inList size => (Cyclic.minimal.{u} n hn).2.2 (membership.mp inList) G size,
    membership.trans (Cyclic.arithmetic hn)⟩

end Arche.Lessons.Astra.ClassificationChanceAndNets2.Hundred
