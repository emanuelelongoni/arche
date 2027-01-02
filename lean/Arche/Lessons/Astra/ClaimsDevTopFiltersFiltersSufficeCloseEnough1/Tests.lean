import Arche.Lessons.Astra.ClaimsDevTopFiltersFiltersSufficeCloseEnough1.Limits
import Arche.Lessons.Astra.ClaimsDevTopFiltersFiltersSufficeCloseEnough1.Interval

namespace Arche.Lessons.Astra.ClaimsDevTopFiltersFiltersSufficeCloseEnough1.Tests

open Filter Topology Limits

def Misses (L : Filter ℝ) (y : ℝ) : Prop :=
  ∃ a b : ℝ, y ∈ Set.Ioo a b ∧ ∀ S ∈ L, ¬ Set.MapsTo f S (Set.Ioo a b)

theorem certificate :
    f 0 = 5/4 ∧ Tendsto f atTop (𝓝 1) ∧ Tendsto f (𝓝[>] 0) (𝓝 2) ∧
    (∀ y : ℝ, ¬ Tendsto f (𝓝[≠] 0) (𝓝 y)) ∧
    (∀ y : ℝ, ¬ Tendsto f (𝓝 0) (𝓝 y)) ∧
    (∀ y : ℝ, y ≠ 1 → Misses atTop y) ∧
    (∀ y : ℝ, y ≠ 2 → Misses (𝓝[>] 0) y) ∧
    (∀ y : ℝ, Misses (𝓝[≠] 0) y ∧ Misses (𝓝 0) y) := by
  have full (y : ℝ) : ¬ Tendsto f (𝓝 0) (𝓝 y) :=
    fun h => punctured y (h.mono_left nhdsWithin_le_nhds)
  exact ⟨by norm_num [f], at_infinity, right, punctured, full,
    fun _ ne => Interval.missed fun h => ne (tendsto_nhds_unique h at_infinity),
    fun _ ne => Interval.missed fun h => ne (tendsto_nhds_unique h right),
    fun y => ⟨Interval.missed (punctured y), Interval.missed (full y)⟩⟩

end Arche.Lessons.Astra.ClaimsDevTopFiltersFiltersSufficeCloseEnough1.Tests
