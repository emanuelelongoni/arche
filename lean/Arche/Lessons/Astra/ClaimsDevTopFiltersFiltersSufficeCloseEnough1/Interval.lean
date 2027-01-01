import Mathlib.Topology.Instances.Real.Lemmas

namespace Arche.Lessons.Astra.ClaimsDevTopFiltersFiltersSufficeCloseEnough1.Interval

open Filter Topology

/-- Failure of convergence is witnessed by an open interval around the target. -/
theorem missed {L : Filter ℝ} {f : ℝ → ℝ} {y : ℝ} (h : ¬ Tendsto f L (𝓝 y)) :
    ∃ a b : ℝ, y ∈ Set.Ioo a b ∧ ∀ S ∈ L, ¬ Set.MapsTo f S (Set.Ioo a b) := by
  obtain ⟨V,hV⟩ := not_forall.mp (mt tendsto_def.mpr h)
  obtain ⟨hy,miss⟩ := not_imp.mp hV
  obtain ⟨a,b,hab,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hy
  exact ⟨a,b,hab,fun _ hS maps => miss (mem_of_superset hS fun _ hx => sub (maps hx))⟩

end Arche.Lessons.Astra.ClaimsDevTopFiltersFiltersSufficeCloseEnough1.Interval
