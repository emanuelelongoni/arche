import Mathlib

namespace Arche.Lessons.Cosets.Statements.DedekindCancellation

open scoped Pointwise

/-- Source: grp.cosets.dedekind-cancellation. The second factor is any set containing 1. -/
theorem dedekindCancellation {G : Type*} [Group G] (H L : Subgroup G) (K : Set G)
    (hHL : H ≤ L) (oneK : 1 ∈ K)
    (intersections : (H : Set G) ∩ K = (L : Set G) ∩ K)
    (products : (H : Set G) * K = (L : Set G) * K) : H = L := by
  refine le_antisymm hHL ?_
  intro x hxL
  have hx : x ∈ (H : Set G) * K :=
    products ▸ Set.mem_mul.mpr ⟨x, hxL, 1, oneK, mul_one x⟩
  obtain ⟨h, hh, k, hk, rfl⟩ := Set.mem_mul.mp hx
  have hkL : k ∈ L := by
    simpa only [inv_mul_cancel_left] using L.mul_mem (L.inv_mem (hHL hh)) hxL
  have hkH : k ∈ (H : Set G) ∩ K := intersections ▸ ⟨hkL, hk⟩
  exact H.mul_mem hh hkH.1

end Arche.Lessons.Cosets.Statements.DedekindCancellation
