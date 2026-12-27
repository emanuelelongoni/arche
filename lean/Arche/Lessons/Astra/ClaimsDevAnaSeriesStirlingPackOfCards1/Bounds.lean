import Mathlib
import Arche.Developments.UnderTheBell.Claim7

namespace Arche.Lessons.Astra.ClaimsDevAnaSeriesStirlingPackOfCards1.Bounds
open Arche.Developments.UnderTheBell.Claim7 Real

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

theorem s1024 : 7.50917567227813383 < S 1024 ∧ S 1024 < 7.50917567227813384 := by
  have h : (7.50917567227813383 : ℚ) < ∑ k ∈ Finset.Icc (1 : ℕ) 1024, 1 / (k : ℚ) ∧
      ∑ k ∈ Finset.Icc (1 : ℕ) 1024, 1 / (k : ℚ) < 7.50917567227813384 := by decide +kernel
  rw [S, sum_cast]
  generalize ∑ k ∈ Finset.Icc (1 : ℕ) 1024, 1 / (k : ℚ) = q at h
  constructor
  · have := (Rat.cast_lt (K := ℝ)).2 h.1
    norm_num at this ⊢
    exact this
  · have := (Rat.cast_lt (K := ℝ)).2 h.2
    norm_num at this ⊢
    exact this

theorem log2 : (0.6931471805599453 : ℝ) < log 2 ∧ log 2 < 0.6931471805599454 := by
  have l := Real.sum_range_le_log_div (x := 1 / 3) (by norm_num) (by norm_num) 19
  have u := Real.log_div_le_sum_range_add (x := 1 / 3) (by norm_num) (by norm_num) 19
  norm_num [Finset.sum_range_succ] at l u
  constructor <;> linarith

theorem log3 : (1.098612288668109 : ℝ) < log 3 ∧ log 3 < 1.098612288668110 := by
  have l := Real.sum_range_le_log_div (x := 1 / 5) (by norm_num) (by norm_num) 13
  have u := Real.log_div_le_sum_range_add (x := 1 / 5) (by norm_num) (by norm_num) 13
  norm_num [Finset.sum_range_succ] at l u
  rw [Real.log_div (by norm_num) (by norm_num)] at l u
  obtain ⟨a,b⟩ := log2
  constructor <;> linarith

theorem euler : (0.57721566490153 : ℝ) < eulerMascheroniConstant ∧
    eulerMascheroniConstant < 0.57721566490155 := by
  obtain ⟨a,b⟩ := gamma_mem (n := 1024) (by norm_num)
  obtain ⟨c,d⟩ := s1024
  obtain ⟨e,f⟩ := log2
  have h := Real.log_pow 2 10
  norm_num [lo,up] at a b h
  constructor <;> linarith

def center : ℕ → ℚ
  | 1 => 0.57721566490153
  | 2 => 1.27036284546148
  | 3 => 1.67582795356964
  | _ => 1.96351002602142

def radius : ℚ := 3/10^14

theorem enclosure (n : ℕ) (hn : 1 ≤ n) (hu : n ≤ 4) :
    |(center n : ℝ) - (eulerMascheroniConstant + log n)| ≤ (radius : ℝ) := by
  obtain ⟨a,b⟩ := euler
  obtain ⟨c,d⟩ := log2
  obtain ⟨e,f⟩ := log3
  have h := Real.log_pow 2 2
  norm_num at h
  interval_cases n <;> norm_num [center,radius,abs_le] <;> constructor <;> linarith

end Arche.Lessons.Astra.ClaimsDevAnaSeriesStirlingPackOfCards1.Bounds
