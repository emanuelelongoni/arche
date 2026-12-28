import Mathlib
namespace Arche.Lessons.Astra.ClaimsNearest1.Closure
open MeasureTheory Set Real Filter Topology
noncomputable section

theorem criterion {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : ℕ → E) (x : E) :
    x ∈ closure (Submodule.span ℝ (Set.range v) : Set E) ↔
    Tendsto (fun n => Metric.infDist x (Submodule.span ℝ (v '' (Finset.range n : Set ℕ)) : Set E)) atTop (𝓝 0) := by
  let U (n : ℕ) := Submodule.span ℝ (v '' (Finset.range n : Set ℕ))
  have mono : Monotone U := fun _ _ h => Submodule.span_mono
    (image_mono (Finset.coe_subset.mpr (Finset.range_mono h)))
  have eq : Submodule.span ℝ (Set.range v) = ⨆ n, U n := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact (le_iSup U (i+1)) (Submodule.subset_span ⟨i, by simp,rfl⟩)
    · exact iSup_le fun _ => Submodule.span_mono (image_subset_range _ _)
  rw [eq, Metric.mem_closure_iff]
  constructor
  · intro h
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    obtain ⟨y,hy,hd⟩ := h ε he
    obtain ⟨i,hi⟩ := (Submodule.mem_iSup_of_directed U mono.directed_le).mp hy
    filter_upwards [eventually_ge_atTop i] with j hj
    rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg]
    exact lt_of_le_of_lt (Metric.infDist_le_dist_of_mem (show y ∈ (U j : Set E) from mono hj hi)) hd
  · intro h ε he
    obtain ⟨n,hn⟩ := (h.eventually (gt_mem_nhds he)).exists
    obtain ⟨y,hy,hd⟩ := (Metric.infDist_lt_iff (show (U n : Set E).Nonempty from ⟨0,(U n).zero_mem⟩)).mp hn
    exact ⟨y, (le_iSup U n) hy, hd⟩

end
end Arche.Lessons.Astra.ClaimsNearest1.Closure
