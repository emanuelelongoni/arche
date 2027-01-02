import Arche.Lessons.Astra.ClaimsDevProbStatisticsRaoBlackwellLargestTicket1.Moments
namespace Arche.Lessons.Astra.ClaimsDevProbStatisticsRaoBlackwellLargestTicket1.Count
open Finset

/-- The first three tickets in sorted order are 1+i, 2+i+j, 3+i+j+k.
Each gap is nonnegative and less than 40. The last ticket is d.
An impossible prefix contributes the empty interval. -/
def low (a b c : ℕ) :=
  (Icc (c+1) 40).filter fun (d : ℕ) => 2*((a+b+c+d : ℚ)/4)-1 < d

def block (i : ℕ) := ∑ j ∈ range 40, ∑ k ∈ range 40,
    (low (1+i) (2+i+j) (3+i+j+k)).card

def failures := (range 40).sum block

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
theorem checkcalc : total (fun i => total (fun j => (36-3*i-2*j)*(36-3*i-2*j+1)) 40) 40 = 31962 := by decide +kernel

lemma row (i j : ℕ) :
    2 * (∑ k ∈ range 40, (low (1+i) (2+i+j) (3+i+j+k)).card) = (36-3*i-2*j)*(36-3*i-2*j+1) := by
  simp only [last]
  exact tri 40 _ (by omega)

lemma slab (i : ℕ) :
    2 * (∑ j ∈ range 40, ∑ k ∈ range 40, (low (1+i) (2+i+j) (3+i+j+k)).card) =
      total (fun j => (36-3*i-2*j)*(36-3*i-2*j+1)) 40 := by
  rw [mul_sum]
  simp only [row]
  exact eval _ _

lemma combine (f g : ℕ → ℕ) (h : ∀ i, 2 * f i = g i)
    (v : total g 40 = 31962) : (∑ i ∈ range 40, f i) = 15981 := by
  have aux : 2 * (∑ i ∈ range 40, f i) = 31962 := by
    rw [mul_sum]
    simp only [h]
    exact (eval _ _).trans v
  omega

theorem count : failures = 15981 :=
  combine block
    (fun i => total (fun j => (36-3*i-2*j)*(36-3*i-2*j+1)) 40) slab checkcalc

theorem fraction :
    (failures : ℚ) / (Nat.choose 40 4 : ℚ) = 15981/91390 ∧
    0.17486 < (failures : ℚ) / (Nat.choose 40 4 : ℚ) ∧
    (failures : ℚ) / (Nat.choose 40 4 : ℚ) < 0.17487 := by
  rw [count, show Nat.choose 40 4 = 91390 by rw [Nat.choose_eq_descFactorial_div_factorial]; decide]
  norm_num

open Moments
theorem certificate :
    (∀ N : ℕ, 4 ≤ N →
    (∑ s ∈ draws N, estimate s) / (draws N).card = N ∧
    (∑ s ∈ draws N, (estimate s - N)^2) / (draws N).card =
      ((N : ℝ)+1)*(N-4)/12) ∧
    (failures : ℚ) / (Nat.choose 40 4 : ℚ) = 15981/91390 ∧
    0.17486 < (failures : ℚ) / (Nat.choose 40 4 : ℚ) ∧
    (failures : ℚ) / (Nat.choose 40 4 : ℚ) < 0.17487 :=
  ⟨moments, fraction⟩

end Arche.Lessons.Astra.ClaimsDevProbStatisticsRaoBlackwellLargestTicket1.Count

