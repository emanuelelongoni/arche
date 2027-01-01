import Mathlib

open Filter
open scoped BigOperators Topology

namespace Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged2.Exceptions

noncomputable def average {m : ℕ} (a : Fin m → ℕ) : ℝ := (∑ i, (a i : ℝ)) / m

noncomputable def exceptional {m : ℕ} (n : ℕ) (a : Fin m → ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun i => (n : ℝ)^2 / 1000 < a i

private theorem average_bound {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (a : Fin m → ℕ)
    (h : average a < (n : ℝ)^2 / 100000) :
    ((exceptional n a).card : ℝ) / m < 1 / 100 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hs : (∑ i ∈ exceptional n a, (n : ℝ)^2 / 1000) ≤ ∑ i, (a i : ℝ) := by
    refine (Finset.sum_le_sum ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun i _ _ => by positivity))
    intro i hi
    exact (Finset.mem_filter.mp hi).2.le
  rw [Finset.sum_const, nsmul_eq_mul] at hs
  have hh := (div_lt_iff₀ hmR).mp h
  apply (div_lt_iff₀ hmR).mpr
  by_contra! hbad
  have hb := mul_le_mul_of_nonneg_right hbad (show (0 : ℝ) ≤ (n : ℝ)^2/1000 by positivity)
  linarith

def rare (n : ℕ) (i : Fin (n+1)) : ℕ := if i = 0 then n^2 else 0

private theorem rare_average (n : ℕ) : average (rare n) = (n : ℝ)^2 / ((n : ℝ)+1) := by
  unfold average rare
  push_cast
  rw [Finset.sum_ite_eq']
  simp

private theorem rare_limit : Tendsto (fun n : ℕ => average (rare n) / (n : ℝ)^2) atTop (𝓝 0) := by
  apply tendsto_one_div_add_atTop_nhds_zero_nat.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  rw [rare_average]
  field_simp [ne_of_gt hnR]

theorem lost_exception (m : ℕ → ℕ) (hm : ∀ n, 0 < m n)
    (count : (n : ℕ) → Fin (m n) → ℕ)
    (h : Tendsto (fun n : ℕ => average (count n) / (n : ℝ)^2) atTop (𝓝 0)) :
    (∀ᶠ n in atTop, average (count n) < (n : ℝ)^2 / 100000) ∧
    (∀ᶠ n in atTop, ((exceptional n (count n)).card : ℝ) / m n < 1 / 100) ∧
    (Tendsto (fun n : ℕ => average (rare n) / (n : ℝ)^2) atTop (𝓝 0) ∧
      ∀ n : ℕ, 0 < n → (n : ℝ)^2 / 1000 < rare n 0) := by
  have hsmall := h.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 100000 by norm_num))
  have hfirst : ∀ᶠ n in atTop, average (count n) < (n : ℝ)^2 / 100000 := by
    filter_upwards [hsmall, eventually_gt_atTop 0] with n hn hnpos
    have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
    have hr := (div_lt_iff₀ (pow_pos hnR 2)).mp hn
    linarith
  refine ⟨hfirst, ?_, rare_limit, ?_⟩
  · filter_upwards [hfirst, eventually_gt_atTop 0] with n h hn
    exact average_bound hn (hm n) (count n) h
  · intro n hn
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hp := pow_pos hnR 2
    simpa [rare] using (show (n : ℝ)^2 / 1000 < (n : ℝ)^2 by linarith)

end Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged2.Exceptions
