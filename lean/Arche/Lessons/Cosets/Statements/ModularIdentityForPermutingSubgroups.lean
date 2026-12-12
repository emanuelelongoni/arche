import Mathlib

namespace Arche.Lessons.Cosets.Statements.ModularIdentityForPermutingSubgroups

open scoped Pointwise

variable {G : Type*} [Group G]

private theorem product_eq_join (H K : Subgroup G)
    (permute : (H : Set G) * (K : Set G) = (K : Set G) * (H : Set G)) :
    (↑(H ⊔ K) : Set G) = (H : Set G) * (K : Set G) := by
  let S := (H : Set G) * (K : Set G)
  have one : (1 : G) ∈ S := Set.mem_mul.mpr ⟨1, H.one_mem, 1, K.one_mem, one_mul _⟩
  have div x (hx : x ∈ S) y (hy : y ∈ S) : x * y⁻¹ ∈ S := by
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.mp hx
    obtain ⟨c, hc, d, hd, rfl⟩ := Set.mem_mul.mp hy
    have swap : (b * d⁻¹) * c⁻¹ ∈ (H : Set G) * (K : Set G) := by
      rw [permute]
      exact Set.mem_mul.mpr ⟨b * d⁻¹, K.mul_mem hb (K.inv_mem hd), c⁻¹, H.inv_mem hc, rfl⟩
    obtain ⟨u, hu, v, hv, eq⟩ := Set.mem_mul.mp swap
    exact Set.mem_mul.mpr ⟨a * u, H.mul_mem ha hu, v, hv, by rw [mul_assoc, eq, mul_inv_rev]; group⟩
  let J := Subgroup.ofDiv S ⟨1, one⟩ div
  have join_le : H ⊔ K ≤ J := sup_le
    (fun x hx => Set.mem_mul.mpr ⟨x, hx, 1, K.one_mem, mul_one _⟩)
    (fun x hx => Set.mem_mul.mpr ⟨1, H.one_mem, x, hx, one_mul _⟩)
  have le_join : J ≤ H ⊔ K := by
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.mp hx
    exact Subgroup.mul_mem_sup ha hb
  exact congrArg (fun T : Subgroup G => (T : Set G)) (le_antisymm join_le le_join)

/-- Source: grp.cosets.modular-identity-for-permuting-subgroups. The cut product
is the underlying set of a subgroup, its factors permute, and the joins agree. -/
theorem modularIdentityForPermutingSubgroups (H K L : Subgroup G) (hHL : H ≤ L)
    (permute : (H : Set G) * (K : Set G) = (K : Set G) * (H : Set G)) :
    (∃ J : Subgroup G, (J : Set G) = (H : Set G) * (↑(K ⊓ L) : Set G)) ∧
    (H : Set G) * (↑(K ⊓ L) : Set G) = (↑(K ⊓ L) : Set G) * (H : Set G) ∧
    H ⊔ (K ⊓ L) = (H ⊔ K) ⊓ L := by
  have cut : (H : Set G) * (↑(K ⊓ L) : Set G) = ((H : Set G) * (K : Set G)) ∩ (L : Set G) := by
    ext x
    constructor
    · intro hx
      obtain ⟨h, hh, k, hk, rfl⟩ := Set.mem_mul.mp hx
      exact ⟨Set.mem_mul.mpr ⟨h, hh, k, hk.1, rfl⟩, L.mul_mem (hHL hh) hk.2⟩
    · rintro ⟨hx, hxL⟩
      obtain ⟨h, hh, k, hk, rfl⟩ := Set.mem_mul.mp hx
      have hkL : k ∈ L := by
        simpa only [inv_mul_cancel_left] using L.mul_mem (L.inv_mem (hHL hh)) hxL
      exact Set.mem_mul.mpr ⟨h, hh, k, ⟨hk, hkL⟩, rfl⟩
  have cut_permute : (H : Set G) * (↑(K ⊓ L) : Set G) = (↑(K ⊓ L) : Set G) * (H : Set G) := by
    rw [cut, permute]
    ext x
    constructor
    · rintro ⟨hx, hxL⟩
      obtain ⟨k, hk, h, hh, rfl⟩ := Set.mem_mul.mp hx
      have hkL : k ∈ L := by
        simpa only [mul_inv_cancel_right] using L.mul_mem hxL (L.inv_mem (hHL hh))
      exact Set.mem_mul.mpr ⟨k, ⟨hk, hkL⟩, h, hh, rfl⟩
    · intro hx
      obtain ⟨k, hk, h, hh, rfl⟩ := Set.mem_mul.mp hx
      exact ⟨Set.mem_mul.mpr ⟨k, hk.1, h, hh, rfl⟩, L.mul_mem hk.2 (hHL hh)⟩
  have smaller := product_eq_join H (K ⊓ L) cut_permute
  refine ⟨⟨H ⊔ (K ⊓ L), smaller⟩, cut_permute, SetLike.coe_injective ?_⟩
  rw [smaller, cut, Subgroup.coe_inf, product_eq_join H K permute]

end Arche.Lessons.Cosets.Statements.ModularIdentityForPermutingSubgroups
