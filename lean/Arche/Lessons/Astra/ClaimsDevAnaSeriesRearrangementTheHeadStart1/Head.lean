import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaSeriesRearrangementTheHeadStart1.Head
open Finset Filter
open scoped Topology

/-- With zero-based indices these denominators run from 2n + 1 to 4n - 1. -/
noncomputable def start (n power : ℕ) : ℝ :=
  ∑ j ∈ range n, 1 / (2*(n:ℝ) + 2*j + 1)^power

lemma bounds (n : ℕ) (hn : 1 ≤ n) :
    start n 2 < 1 / (4 * (n:ℝ)) ∧ 1/4 < start n 1 := by
  have hp : (0:ℝ) < n := by positivity
  have hem : (range n).Nonempty := ⟨0,mem_range.mpr hn⟩
  constructor
  · calc
      start n 2 < ∑ _j ∈ range n, 1 / (2*(n:ℝ))^2 := by
        refine sum_lt_sum_of_nonempty hem fun j _ => ?_
        exact one_div_lt_one_div_of_lt (by positivity)
          (pow_lt_pow_left₀ (by linarith [Nat.cast_nonneg (α := ℝ) j]) (by positivity) (by decide))
      _ = 1 / (4 * (n:ℝ)) := by
        rw [sum_const,card_range,nsmul_eq_mul]
        field_simp; norm_num
  · calc
      (1:ℝ)/4 = ∑ _j ∈ range n, 1 / (4*(n:ℝ)) := by
        rw [sum_const,card_range,nsmul_eq_mul]
        field_simp
      _ < start n 1 := by
        refine sum_lt_sum_of_nonempty hem fun j hj => ?_
        have hj' : (j:ℝ)+1 ≤ n := by exact_mod_cast mem_range.mp hj
        rw [pow_one]
        exact one_div_lt_one_div_of_lt (by positivity) (by linarith)

theorem certificate :
    (∀ n : ℕ, 1 ≤ n → start n 2 < 1 / (4 * (n:ℝ))) ∧
    Tendsto (fun n => start n 2) atTop (𝓝 0) ∧
    (∀ n : ℕ, 1 ≤ n → 1/4 < start n 1) := by
  refine ⟨fun n h => (bounds n h).1,?_,fun n h => (bounds n h).2⟩
  have lim : Tendsto (fun n : ℕ => (1:ℝ) / (4*n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
  refine squeeze_zero' (Eventually.of_forall fun n => ?_) ?_ lim
  · unfold start; positivity
  · exact (eventually_ge_atTop 1).mono fun n hn => (bounds n hn).1.le

end Arche.Lessons.Astra.ClaimsDevAnaSeriesRearrangementTheHeadStart1.Head
