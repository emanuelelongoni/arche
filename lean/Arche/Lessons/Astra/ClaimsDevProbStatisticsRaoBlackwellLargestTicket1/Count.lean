import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevProbStatisticsRaoBlackwellLargestTicket1.Count
open Finset

/-- The first three tickets in sorted order are 1+i, 2+i+j, 3+i+j+k.
Each gap is nonnegative and less than 40. The last ticket is d.
An impossible prefix contributes the empty interval. -/
def low (a b c : ℕ) :=
  (Icc (c+1) 40).filter fun d => 2*((a+b+c+d : ℚ)/4)-1 < d

def failures := ∑ i ∈ range 40, ∑ j ∈ range 40, ∑ k ∈ range 40,
    (low (1+i) (2+i+j) (3+i+j+k)).card

lemma last (i j k : ℕ) :
    (low (1+i) (2+i+j) (3+i+j+k)).card = 36-3*i-2*j-k := by
  have eq : low (1+i) (2+i+j) (3+i+j+k) = Icc (5+3*i+2*j+k) 40 := by
    ext d
    simp only [low,mem_filter,mem_Icc]
    have iff : 2*((↑(1+i : ℕ)+↑(2+i+j : ℕ)+↑(3+i+j+k : ℕ)+(d : ℚ))/4)-1 < d ↔
        (4+3*i+2*j+k : ℕ) < d := by
      rw [← Nat.cast_lt (α := ℚ)]
      push_cast
      constructor <;> intro h <;> linarith
    rw [iff]
    omega
  rw [eq,Nat.card_Icc]
  omega

lemma tri (m n : ℕ) (h : n ≤ m) :
    2 * (∑ k ∈ range m, (n-k)) = n*(n+1) := by
  induction m generalizing n with
  | zero => simp [show n=0 by omega]
  | succ m ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [sum_range_succ', mul_add]
      simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, ih n (by omega)]
      ring

def total (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => total f n + f n

lemma eval (f : ℕ → ℕ) (n : ℕ) : ∑ i ∈ range n, f i = total f n := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [sum_range_succ, ih, total]

set_option maxHeartbeats 1500000 in
theorem count : failures = 15981 := by
  suffices 2 * failures = 31962 by omega
  unfold failures
  simp_rw [last]
  rw [mul_sum]
  simp_rw [mul_sum,tri 40 _ (by omega)]
  simp_rw [eval]
  decide +kernel

theorem fraction :
    (failures : ℚ) / (Nat.choose 40 4 : ℚ) = 15981/91390 ∧
    0.17486 < (failures : ℚ) / (Nat.choose 40 4 : ℚ) ∧
    (failures : ℚ) / (Nat.choose 40 4 : ℚ) < 0.17487 := by
  rw [count, show Nat.choose 40 4 = 91390 by decide +kernel]
  norm_num

end Arche.Lessons.Astra.ClaimsDevProbStatisticsRaoBlackwellLargestTicket1.Count

