import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevAnaFourierGibbsGettingWorse2.Sums
open Finset
noncomputable section
set_option maxHeartbeats 800000

def P0 (x : ℝ) := (1/1)*x^1
lemma sum0 (n : ℕ) : (∑ k ∈ range n, ((k:ℝ)+1)^0) = P0 n := by
  induction n with
  | zero => simp [P0]
  | succ n ih =>
    rw [sum_range_succ,ih]
    unfold P0
    push_cast
    ring

def P2 (x : ℝ) := (1/3)*x^3 + (1/2)*x^2 + (1/6)*x^1
lemma sum2 (n : ℕ) : (∑ k ∈ range n, ((k:ℝ)+1)^2) = P2 n := by
  induction n with
  | zero => simp [P2]
  | succ n ih =>
    rw [sum_range_succ,ih]
    unfold P2
    push_cast
    ring

def P4 (x : ℝ) := (1/5)*x^5 + (1/2)*x^4 + (1/3)*x^3 + (-1/30)*x^1
lemma sum4 (n : ℕ) : (∑ k ∈ range n, ((k:ℝ)+1)^4) = P4 n := by
  induction n with
  | zero => simp [P4]
  | succ n ih =>
    rw [sum_range_succ,ih]
    unfold P4
    push_cast
    ring

def P6 (x : ℝ) := (1/7)*x^7 + (1/2)*x^6 + (1/2)*x^5 + (-1/6)*x^3 + (1/42)*x^1
lemma sum6 (n : ℕ) : (∑ k ∈ range n, ((k:ℝ)+1)^6) = P6 n := by
  induction n with
  | zero => simp [P6]
  | succ n ih =>
    rw [sum_range_succ,ih]
    unfold P6
    push_cast
    ring

def P8 (x : ℝ) := (1/9)*x^9 + (1/2)*x^8 + (2/3)*x^7 + (-7/15)*x^5 + (2/9)*x^3 + (-1/30)*x^1
lemma sum8 (n : ℕ) : (∑ k ∈ range n, ((k:ℝ)+1)^8) = P8 n := by
  induction n with
  | zero => simp [P8]
  | succ n ih =>
    rw [sum_range_succ,ih]
    unfold P8
    push_cast
    ring

def P10 (x : ℝ) := (1/11)*x^11 + (1/2)*x^10 + (5/6)*x^9 + (-1/1)*x^7 + (1/1)*x^5 + (-1/2)*x^3 + (5/66)*x^1
lemma sum10 (n : ℕ) : (∑ k ∈ range n, ((k:ℝ)+1)^10) = P10 n := by
  induction n with
  | zero => simp [P10]
  | succ n ih =>
    rw [sum_range_succ,ih]
    unfold P10
    push_cast
    ring

def P12 (x : ℝ) := (1/13)*x^13 + (1/2)*x^12 + (1/1)*x^11 + (-11/6)*x^9 + (22/7)*x^7 + (-33/10)*x^5 + (5/3)*x^3 + (-691/2730)*x^1
lemma sum12 (n : ℕ) : (∑ k ∈ range n, ((k:ℝ)+1)^12) = P12 n := by
  induction n with
  | zero => simp [P12]
  | succ n ih =>
    rw [sum_range_succ,ih]
    unfold P12
    push_cast
    ring

def P14 (x : ℝ) := (1/15)*x^15 + (1/2)*x^14 + (7/6)*x^13 + (-91/30)*x^11 + (143/18)*x^9 + (-143/10)*x^7 + (91/6)*x^5 + (-691/90)*x^3 + (7/6)*x^1
lemma sum14 (n : ℕ) : (∑ k ∈ range n, ((k:ℝ)+1)^14) = P14 n := by
  induction n with
  | zero => simp [P14]
  | succ n ih =>
    rw [sum_range_succ,ih]
    unfold P14
    push_cast
    ring

end
end Arche.Lessons.Astra.ClaimsDevAnaFourierGibbsGettingWorse2.Sums
