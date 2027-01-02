import Mathlib

open Filter Topology Set
namespace Arche.Lessons.Astra.ClaimsAnaExchangeUniform2.Neighbours

theorem certificate :
    (∀ {X : Type*} [Finite X] (F : ℕ → X → ℝ) (f : X → ℝ),
      (∀ x, Tendsto (fun n => F n x) atTop (𝓝 (f x))) → TendstoUniformly F f atTop) ∧
    (∃ l : ℝ, Tendsto (fun n => ∑ i ∈ Finset.range n,
      (-1 : ℝ)^(i+1) / (i+1)) atTop (𝓝 l)) ∧
    Tendsto (fun n => ∑ i ∈ Finset.range n, (1 / (i+1) : ℝ)) atTop atTop ∧
    (∀ (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ),
      (∀ x, ∃ s ∈ 𝓝 x, TendstoUniformlyOn F f atTop s) ↔
      (∀ a b : ℝ, TendstoUniformlyOn F f atTop (Icc a b))) ∧
    ∀ n : ℕ, ∀ x ∈ Icc (0 : ℝ) 1, x^n = 1/2 →
      |x^n - (if x = 1 then 1 else 0)| = 1/2 := by
  refine ⟨?_, ?_, Real.tendsto_sum_range_one_div_nat_succ_atTop, ?_, ?_⟩
  · intro X _ F f h
    refine Metric.tendstoUniformly_iff.mpr fun ε he => eventually_all.mpr fun x => ?_
    filter_upwards [(h x).eventually (Metric.ball_mem_nhds _ he)] with n hn
    rw [dist_comm]
    exact hn
  · have ha : Antitone (fun i : ℕ => 1 / ((i:ℝ)+1)) := by
      intro i j hij
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
    obtain ⟨l,hl⟩ := ha.tendsto_alternating_series_of_tendsto_zero
      tendsto_one_div_add_atTop_nhds_zero_nat
    refine ⟨-l, ?_⟩
    simpa [pow_succ, div_eq_mul_inv, Finset.sum_neg_distrib] using hl.neg
  · intro F f
    constructor
    · intro h a b
      have loc : TendstoLocallyUniformly F f atTop := by
        refine Metric.tendstoLocallyUniformly_iff.mpr fun ε he x => ?_
        obtain ⟨t,ht,hu⟩ := h x
        exact ⟨t,ht,Metric.tendstoUniformlyOn_iff.mp hu ε he⟩
      exact ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
        isCompact_Icc).mp loc.tendstoLocallyUniformlyOn)
    · intro h x
      exact ⟨Icc (x-1) (x+1), Icc_mem_nhds (by linarith) (by linarith), h _ _⟩
  · intro n x _ h
    have hx : x ≠ 1 := by rintro rfl; norm_num at h
    rw [ite_eq_right hx, sub_zero, h, abs_of_pos (by norm_num)]

end Arche.Lessons.Astra.ClaimsAnaExchangeUniform2.Neighbours
