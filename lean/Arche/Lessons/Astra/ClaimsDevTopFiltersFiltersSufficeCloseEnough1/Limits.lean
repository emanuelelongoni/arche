import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevTopFiltersFiltersSufficeCloseEnough1.Limits
open Filter Topology

noncomputable def f (t : ℝ) :=
  if 0 < t then 1 + Real.cos (3*t)/(1+t)
  else if t < 0 then 1/2 - t/5 else 5/4

lemma at_infinity : Tendsto f atTop (𝓝 1) := by
  apply Metric.tendsto_nhds.mpr
  intro ε pos
  filter_upwards [eventually_gt_atTop (1/ε)] with t ht
  have ht0 : 0 < t := lt_trans (by positivity) ht
  rw [f, ite_eq_left ht0, Real.dist_eq, add_sub_cancel_left, abs_div, abs_of_pos
    (show 0 < 1+t by positivity)]
  apply (div_lt_iff₀ (by positivity : 0 < 1+t)).mpr
  have aux := (div_lt_iff₀ pos).mp ht
  nlinarith [Real.abs_cos_le_one (3*t)]

lemma right : Tendsto f (𝓝[>] 0) (𝓝 2) := by
  let g := fun t : ℝ => 1 + Real.cos (3*t)/(1+t)
  have hc : ContinuousAt g 0 := by unfold g; fun_prop (disch := norm_num)
  have e : g 0 = 2 := by norm_num [g]
  rw [← e]
  apply (hc.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (ite_eq_left (show 0 < t from ht) : f t = g t).symm

lemma left : Tendsto f (𝓝[<] 0) (𝓝 (1/2)) := by
  let g := fun t : ℝ => 1/2 - t/5
  have hc : ContinuousAt g 0 := by unfold g; fun_prop
  have e : g 0 = 1/2 := by norm_num [g]
  rw [← e]
  apply (hc.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have neg : t < 0 := ht
  simp [g, f, neg, neg.not_gt]

lemma punctured (y : ℝ) : ¬ Tendsto f (𝓝[≠] 0) (𝓝 y) := by
  intro h
  have a := tendsto_nhds_unique left (h.mono_left (nhdsLT_le_nhdsNE 0))
  have b := tendsto_nhds_unique right (h.mono_left (nhdsGT_le_nhdsNE 0))
  linarith

end Arche.Lessons.Astra.ClaimsDevTopFiltersFiltersSufficeCloseEnough1.Limits
