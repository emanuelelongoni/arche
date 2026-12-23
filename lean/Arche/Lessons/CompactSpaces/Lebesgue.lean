import Mathlib

open Set Filter Topology Metric

namespace Arche.Lessons.CompactSpaces.Lebesgue

/-- top.compact.lebesgue-number.proof -/
theorem radius {X ι : Type*} [MetricSpace X] [CompactSpace X]
    (U : ι → Set X) (ho : ∀ i, IsOpen (U i)) (hc : ∀ x, ∃ i, x ∈ U i) :
    ∃ δ > 0, ∀ x, ∃ i, ball x δ ⊆ U i := by
  by_contra! h
  choose x hx using fun n : ℕ => h (1 / ((n : ℝ) + 1)) (by positivity)
  obtain ⟨a, _, φ, hm, ht⟩ := isCompact_univ.tendsto_subseq (fun n => mem_univ (x n))
  obtain ⟨i, hi⟩ := hc a
  obtain ⟨s, hs, sub⟩ := Metric.isOpen_iff.mp (ho i) a hi
  have small : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨k, hk, hr⟩ := ((Metric.tendsto_nhds.mp ht _ (half_pos hs)).and
    ((small.comp hm.tendsto_atTop).eventually (gt_mem_nhds (half_pos hs)))).exists
  apply hx (φ k) i
  intro y hy
  apply sub
  simp only [Function.comp_apply] at hk hr
  rw [mem_ball] at hy ⊢
  linarith [dist_triangle y (x (φ k)) a]


end Arche.Lessons.CompactSpaces.Lebesgue
