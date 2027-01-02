import Arche.Lessons.Products.InternalSemidirectProducts
import Mathlib

namespace Arche.Lessons.Astra.ProductsInternalSemidirectProduct1.Intermediate

open Subgroup
open scoped Pointwise

section
variable {G : Type*} [Group G] {N H : Subgroup G} [N.Normal]


open Arche.Lessons.Products.InternalSemidirectProducts

theorem certificate (c : N.IsComplement' H) :
    (∀ K : Subgroup G, N ≤ K →
      (N.subgroupOf K).Normal ∧ (N.subgroupOf K).IsComplement' (H.subgroupOf K) ∧
      (N : Set G) * (↑(K ⊓ H) : Set G) = K ∧ (K.Normal ↔ (K.subgroupOf H).Normal)) ∧
    (∃ e : {K : Subgroup G // N ≤ K} ≃ Subgroup H,
      (∀ K, e K = K.val.subgroupOf H) ∧
      (∀ L, (e.symm L).val = N ⊔ L.map H.subtype ∧
        ((e.symm L).val : Set G) = (N : Set G) * (↑(L.map H.subtype) : Set G))) ∧
    (∀ M : Subgroup G, ∀ [M.Normal], M ≤ N →
      let q := QuotientGroup.mk' M
      (N.map q).Normal ∧ (N.map q).IsComplement' ((H ⊔ M).map q) ∧
        ∃ e : H ≃* (H ⊔ M).map q, ∀ h : H, (e h).val = q h) := by
  have fact := (internalFactorisesIffFullProduct N H).mpr (IsComplement.mul_eq c)
  have meet := c.disjoint.eq_bot
  have back (K : Subgroup G) (inc : N ≤ K) : N ⊔ (K.subgroupOf H).map H.subtype = K := by
    rw [subgroupOf_map_subtype, inf_comm K H]
    exact internalJoinAfterComplementIntersection N H fact inc
  have forth (L : Subgroup H) : (N ⊔ L.map H.subtype).subgroupOf H = L := by
    apply map_subtype_inj.mp
    rw [subgroupOf_map_subtype]
    exact internalComplementIntersectionAfterJoin N H meet (map_subtype_le L)
  refine ⟨?_, ?_, ?_⟩
  · intro K inc
    have product := internalIntermediateProduct N H fact inc
    refine ⟨inferInstance, isComplement'_of_disjoint_and_mul_eq_univ ?_ ?_,
      by rw [inf_comm]; exact product, ?_⟩
    · apply disjoint_iff.mpr
      apply bot_unique
      intro x hx
      have both : (x : G) ∈ N ⊓ H := ⟨hx.1, hx.2⟩
      rw [meet, mem_bot] at both
      exact mem_bot.mpr (Subtype.ext both)
    · apply Set.eq_univ_iff_forall.mpr
      intro x
      obtain ⟨n, hn, h, hh, eq⟩ := Set.mem_mul.mp (product.symm ▸ x.property :
        (x : G) ∈ (N : Set G) * (↑(H ⊓ K) : Set G))
      exact Set.mem_mul.mpr ⟨⟨n, inc hn⟩, hn, ⟨h,hh.2⟩, hh.1, Subtype.ext eq⟩
    · refine ⟨fun _ => inferInstance, fun hn => ?_⟩
      have hn' := internalIntermediateNormalFromComplement N H fact (map_subtype_le (K.subgroupOf H))
        (by rw [← comap_subtype, comap_map_eq_self_of_injective H.subtype_injective]; exact hn)
      rwa [back K inc] at hn'
  · let e : {K : Subgroup G // N ≤ K} ≃ Subgroup H := {
      toFun := fun K => K.val.subgroupOf H
      invFun := fun L => ⟨N ⊔ L.map H.subtype, le_sup_left⟩
      left_inv := fun K => Subtype.ext (back K.val K.property)
      right_inv := forth
    }
    exact ⟨e, fun _ => rfl, fun L => ⟨rfl, coe_mul_of_right_le_normalizer_left _ _
      (by rw [normalizer_eq_top]; exact le_top)⟩⟩
  · intro M nm inc
    obtain ⟨norm, disj, full⟩ := internalQuotientFactorsByDedekind N H inc fact meet
    exact ⟨norm, isComplement'_of_disjoint_and_mul_eq_univ (disjoint_iff.mpr disj)
      ((internalFactorisesIffFullProduct _ _).mp full),
      internalComplementImageIsomorphism N H inc meet, fun _ => rfl⟩


end
end Arche.Lessons.Astra.ProductsInternalSemidirectProduct1.Intermediate
