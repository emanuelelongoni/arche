import Arche.Lessons.Astra.ClaimsDevAnaSeriesRearrangementTheHeadStart1.Shared
import Arche.Lessons.Astra.ClaimsDevAnaSeriesRearrangementTheHeadStart1.Diagonal
import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevAnaSeriesRearrangementTheHeadStart1.Table

open Filter Finset
open scoped Topology
open Arche.Lessons.Astra.ClaimsDevAnaSeriesRearrangementTheHeadStart1.Shared

noncomputable def square (n : ℕ) := ∑ i ∈ range (n+1), ∑ k ∈ range (n+1), a i * a k
noncomputable def triangle (n : ℕ) := ∑ i ∈ range (n+1), ∑ k ∈ range (n+1-i), a i * a k
noncomputable def corner (n : ℕ) :=
  ∑ i ∈ range (n+1), ∑ k ∈ (range (n+1)).filter (fun k => i+k > n), a i * a k

example : triangle 0 = 1 ∧ corner 0 = 0 := by norm_num [triangle, corner, a, sum_filter]

lemma splitSum (n : ℕ) : square n - corner n = triangle n := by
  unfold square corner triangle
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  have r : range (n+1-i) = (range (n+1)).filter (fun k => ¬ i+k > n) := by
    ext k
    simp only [mem_filter,mem_range]
    omega
  rw [r,sub_eq_iff_eq_add,add_comm (G := ℝ)]
  exact (sum_filter_add_sum_filter_not (range (n+1)) (fun k => i+k > n) (fun k => a i*a k)).symm

lemma diff (n : ℕ) : triangle (n+1) - triangle n =
    ∑ i ∈ range (n+1+1), a i * a (n+1-i) := by
  unfold triangle
  rw [sum_range_succ _ (n+1),sum_range_succ (fun i => a i * a (n+1-i)) (n+1)]
  rw [show n+1+1-(n+1) = 1 by omega, sum_range_one, Nat.sub_self,add_sub_right_comm]
  congr 1
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  rw [show n+1+1-i = n+1-i+1 by have := mem_range.mp hi; omega, sum_range_succ]
  ring

lemma converges : ∃ L, Tendsto square atTop (𝓝 L) := by
  let f (i : ℕ) := (Real.sqrt ((i:ℝ)+1))⁻¹
  have dec : Antitone f := by
    intro i j h
    exact one_div_le_one_div_of_le (by positivity : 0 < Real.sqrt ((i:ℝ)+1))
      (Real.sqrt_le_sqrt (by gcongr)) |>.trans_eq (one_div _)
      |>.trans' (one_div _).symm.le
  have t : Tendsto f atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp (tendsto_atTop_mono (fun i : ℕ => show (i:ℝ) ≤ i+1 by linarith) tendsto_natCast_atTop_atTop)).inv_tendsto_atTop
  obtain ⟨L,h⟩ := dec.tendsto_alternating_series_of_tendsto_zero t
  have s := h.comp (tendsto_add_atTop_nat 1)
  refine ⟨L*L, ?_⟩
  unfold square
  simpa only [Function.comp_def, a,div_eq_mul_inv,f,sum_mul_sum] using s.mul s

theorem certificate :
    (∃ L, Tendsto square atTop (𝓝 L)) ∧
    (¬ ∃ L, Tendsto triangle atTop (𝓝 L)) ∧
    ¬ Tendsto corner atTop (𝓝 0) := by
  have bad : ¬ ∃ L, Tendsto triangle atTop (𝓝 L) := by
    rintro ⟨L,h⟩
    have d := ((h.comp (tendsto_add_atTop_nat 1)).sub h).abs
    simp only [Function.comp_def,sub_self,abs_zero] at d
    obtain ⟨n,hn⟩ := (d.eventually (gt_mem_nhds zero_lt_one)).exists
    rw [diff] at hn
    exact (Diagonal.big (n+1)).not_gt hn
  refine ⟨converges,bad,?_⟩
  intro h
  obtain ⟨L,s⟩ := converges
  exact bad ⟨L,by simpa only [splitSum,sub_zero] using s.sub h⟩

end Arche.Lessons.Astra.ClaimsDevAnaSeriesRearrangementTheHeadStart1.Table
