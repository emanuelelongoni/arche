import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic

namespace Arche.Lessons.Hypergeometric.Franel
open Finset

/-- comb.count.vandermonde (a), with the summation index written as a range. -/
private lemma vandermonde (p q r : ℕ) :
    ∑ i ∈ range (r+1), p.choose i * q.choose (r-i) = (p+q).choose r := by
  rw [Nat.add_choose_eq,
    Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => p.choose i * q.choose j)]

/-- Step 1. Expand the upper number `2k = k + k` and exchange the sums. -/
private lemma expand (n : ℕ) :
    ∑ k ∈ range (n+1), n.choose k ^ 2 * (2*k).choose n =
      ∑ i ∈ range (n+1), ∑ k ∈ range (n+1),
        (n.choose k * k.choose i) * (n.choose k * k.choose (n-i)) := by
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  rw [two_mul, ← vandermonde k k n, mul_sum]
  exact sum_congr rfl fun i _ => by ring

/-- Step 2, first equation: choose `k` of `n` objects and `i` of these `k`. -/
private lemma exchange {n i k : ℕ} (hi : i ≤ k) :
    n.choose k * k.choose i = n.choose i * (n-i).choose (k-i) :=
  Nat.choose_mul hi

/-- Step 2, second equation, from the first with `n-i` in place of `i`. -/
private lemma exchange' {n i k : ℕ} (hi : i ≤ n) (hk : k ≤ n) :
    n.choose k * k.choose (n-i) = n.choose i * i.choose (n-k) := by
  rcases le_or_gt (n-i) k with h | h
  · rw [exchange h, Nat.choose_symm hi, Nat.sub_sub_self hi,
      ← Nat.choose_symm (show n-k ≤ i by omega)]
    congr 2; omega
  · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (show i < n-k by omega),
      Nat.mul_zero, Nat.mul_zero]

/-- Step 3, the inner sum. The places `k < i` carry the factor `binom(n-i,k-i) = 0`. -/
private lemma inner {n i : ℕ} (hi : i ≤ n) :
    ∑ k ∈ Ico i (n+1), (n-i).choose (k-i) * i.choose (n-k) = n.choose i := by
  rw [sum_Ico_eq_sum_range, show n+1-i = (n-i)+1 by omega]
  calc _ = ∑ j ∈ range (n-i+1), (n-i).choose j * i.choose (n-i-j) :=
        sum_congr rfl fun j _ => by
          rw [Nat.add_sub_cancel_left, show n-(i+j) = n-i-j by omega]
    _ = n.choose i := by rw [vandermonde, Nat.sub_add_cancel hi, Nat.choose_symm hi]

/-- comb.hypergeometric.franel.proof. The identity, and the first five of Franel's numbers. -/
theorem franel (n : ℕ) :
    (∑ k ∈ range (n+1), n.choose k ^ 3 = ∑ k ∈ range (n+1), n.choose k ^ 2 * (2*k).choose n) ∧
    (List.range 5).map (fun n => ∑ k ∈ range (n+1), n.choose k ^ 3) = [1, 2, 10, 56, 346] := by
  refine ⟨?_, by decide⟩
  rw [expand]
  apply sum_congr rfl
  intro i hi
  have hi := Nat.le_of_lt_succ (mem_range.mp hi)
  have small : ∑ k ∈ range (n+1), (n.choose k * k.choose i) * (n.choose k * k.choose (n-i)) =
      ∑ k ∈ Ico i (n+1), (n.choose k * k.choose i) * (n.choose k * k.choose (n-i)) := by
    symm
    apply sum_subset (fun k hk => mem_range.mpr (mem_Ico.mp hk).2)
    intro k hk hk'
    have : k < i := by simp only [mem_range, mem_Ico] at hk hk'; omega
    simp [Nat.choose_eq_zero_of_lt this]
  have factor : ∑ k ∈ Ico i (n+1), (n.choose k * k.choose i) * (n.choose k * k.choose (n-i)) =
      n.choose i ^ 2 * ∑ k ∈ Ico i (n+1), (n-i).choose (k-i) * i.choose (n-k) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro k hk
    have hk := mem_Ico.mp hk
    rw [exchange hk.1, exchange' hi (Nat.le_of_lt_succ hk.2)]
    ring
  rw [small, factor, inner hi]
  ring

end Arche.Lessons.Hypergeometric.Franel
