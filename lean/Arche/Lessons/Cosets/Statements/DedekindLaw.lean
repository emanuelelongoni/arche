import Mathlib

namespace Arche.Lessons.Cosets.Statements.DedekindLaw

open scoped Pointwise

/-- Source: grp.cosets.dedekind-law. Both identities hold for arbitrary subsets
when the first subset is contained in the subgroup that cuts the product. -/
theorem dedekindLaw {G : Type*} [Group G] (L : Subgroup G) (H K : Set G)
    (hHL : H ⊆ (L : Set G)) :
    H * (K ∩ (L : Set G)) = (H * K) ∩ (L : Set G) ∧
      (K ∩ (L : Set G)) * H = (K * H) ∩ (L : Set G) := by
  constructor
  · ext x
    constructor
    · intro hx
      obtain ⟨h, hh, k, hk, rfl⟩ := Set.mem_mul.mp hx
      exact ⟨Set.mem_mul.mpr ⟨h, hh, k, hk.1, rfl⟩, L.mul_mem (hHL hh) hk.2⟩
    · rintro ⟨hx, hxL⟩
      obtain ⟨h, hh, k, hk, rfl⟩ := Set.mem_mul.mp hx
      have hkL : k ∈ L := by
        simpa only [inv_mul_cancel_left] using L.mul_mem (L.inv_mem (hHL hh)) hxL
      exact Set.mem_mul.mpr ⟨h, hh, k, ⟨hk, hkL⟩, rfl⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨k, hk, h, hh, rfl⟩ := Set.mem_mul.mp hx
      exact ⟨Set.mem_mul.mpr ⟨k, hk.1, h, hh, rfl⟩, L.mul_mem hk.2 (hHL hh)⟩
    · rintro ⟨hx, hxL⟩
      obtain ⟨k, hk, h, hh, rfl⟩ := Set.mem_mul.mp hx
      have hkL : k ∈ L := by
        simpa only [mul_inv_cancel_right] using L.mul_mem hxL (L.inv_mem (hHL hh))
      exact Set.mem_mul.mpr ⟨k, ⟨hk, hkL⟩, h, hh, rfl⟩

end Arche.Lessons.Cosets.Statements.DedekindLaw
