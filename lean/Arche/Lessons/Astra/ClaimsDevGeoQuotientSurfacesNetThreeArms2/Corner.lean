import Mathlib

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsDevGeoQuotientSurfacesNetThreeArms2.Corner

open Filter Topology Finset

/-- Lines are indexed as in the chain theorem. A crossing is indexed by
the smaller of two consecutive indices, since there are no triple points. -/
theorem six :
    (Icc 1 (6 - 1 : ℕ)).card = 5 ∧
    ((Icc 1 (6 - 1 : ℕ)).filter fun k => k + 1 ∈ Icc 1 (6 - 1 : ℕ)).card = 4 ∧
    (∀ t : ℂ, t ≠ 0 → (2 * t^2)^2 / t^4 = 4) ∧
    Tendsto (fun t : ℂ => (2 * t^2)^2 / t^4) (𝓝[≠] 0) (𝓝 4) := by
  have eq (t : ℂ) (ht : t ≠ 0) : (2 * t^2)^2 / t^4 = 4 := by
    field_simp
    <;> ring
  refine ⟨by decide, by decide, eq, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (eq t ht).symm

end Arche.Lessons.Astra.ClaimsDevGeoQuotientSurfacesNetThreeArms2.Corner

