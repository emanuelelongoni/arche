import Mathlib

namespace Arche.Lessons.Astra.ClaimsWalks1.Drops

open Finset Filter
noncomputable section

def S (N : ℕ) : ℝ := ∑ n ∈ Finset.range N, 1 / (8*(n:ℝ)+4)
def height (N n : ℕ) : ℝ := 1 - S (min n N) / S N

lemma pos {N : ℕ} (h : 0 < N) : 0 < S N := by
  exact sum_pos (fun n _ => by positivity) ⟨0, mem_range.mpr h⟩

lemma base (N : ℕ) : height N 0 = 1 := by simp [height,S]

lemma outside {N n : ℕ} (h : 0 < N) (l : N ≤ n) : height N n = 0 := by
  rw [height,min_eq_right l,div_self (pos h).ne',sub_self]

lemma fall {N n : ℕ} (l : n < N) :
    height N n - height N (n+1) = 1 / ((8*(n:ℝ)+4)*S N) := by
  have recS : S (n+1) = S n + 1 / (8*(n:ℝ)+4) := sum_range_succ _ _
  rw [height,height,min_eq_left l.le,min_eq_left l,recS,add_div,div_div]
  ring

lemma area {N : ℕ} (h : 0 < N) :
    (∑ n ∈ Finset.range N, (8*(n:ℝ)+4)*(height N n-height N (n+1))^2) = 1/S N := by
  have hp := pos h
  calc
    _ = ∑ n ∈ range N, 1 / (8*(n:ℝ)+4) / S N ^ 2 := by
      apply sum_congr rfl
      intro n hn
      rw [fall (mem_range.mp hn)]
      field_simp
    _ = S N / S N ^ 2 := by rw [← Finset.sum_div]; rfl
    _ = 1/S N := by field_simp

lemma small : Filter.Tendsto (fun N => 1 / S N) Filter.atTop (nhds 0) := by
  have big : Tendsto S atTop atTop := by
    refine tendsto_atTop_mono ?_
      (Real.tendsto_sum_range_one_div_nat_succ_atTop.atTop_div_const (by norm_num : (0:ℝ)<8))
    intro N
    rw [sum_div]
    apply sum_le_sum
    intro i _
    rw [div_div]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  simpa only [one_div, Pi.inv_def] using big.inv_tendsto_atTop

end
end Arche.Lessons.Astra.ClaimsWalks1.Drops
