import Arche.Lessons.Cosets.Index
import Arche.Lessons.Cosets.Poincare

namespace Arche.Lessons.Cosets.CardinalIndices
open scoped Pointwise
variable {G : Type*} [Group G]

-- W40. The existing embedding descends by the simultaneous coset criterion.
theorem poincare (H K : Subgroup G) :
    Cardinal.mk (G ⧸ H ⊓ K) ≤ Cardinal.mk (G ⧸ H) * Cardinal.mk (G ⧸ K) := by
  have bound : Cardinal.mk (G ⧸ H ⊓ K) ≤ Cardinal.mk ((G ⧸ H) × (G ⧸ K)) :=
    Cardinal.mk_le_of_injective (Poincare.cosetPairEmbedding H K).injective
  simpa only [Cardinal.mk_prod, Cardinal.lift_id] using bound

-- Preserve the actual bijection of Poincare.exercise07RelativeIndices before taking cardinalities.
private noncomputable def sendCoset (H K L : Subgroup G)
    (hLe : H ≤ L) : (H ⧸ K.subgroupOf H) → (L ⧸ K.subgroupOf L) :=
  Quotient.lift (fun h : H => (Subgroup.inclusion hLe h : L ⧸ K.subgroupOf L)) (fun a b rel => by
    have mem : a⁻¹ * b ∈ K.subgroupOf H := QuotientGroup.leftRel_apply.mp rel
    exact QuotientGroup.eq.mpr mem)

noncomputable def diamond (H K L : Subgroup G) (carrier : (L : Set G) = (H : Set G) * K) :
    (H ⧸ K.subgroupOf H) ≃ (L ⧸ K.subgroupOf L) := by
  have le : H ≤ L := by
    intro x hx
    change x ∈ (L : Set G)
    rw [carrier]
    exact Set.mem_mul.mpr ⟨x, hx, 1, K.one_mem, mul_one _⟩
  let f := sendCoset H K L le
  have inj : Function.Injective f := by
    intro a b eq
    induction a using Quotient.inductionOn' with
    | _ a =>
      induction b using Quotient.inductionOn' with
      | _ b =>
        have translated : (Subgroup.inclusion le a : L ⧸ K.subgroupOf L) =
            (Subgroup.inclusion le b : L ⧸ K.subgroupOf L) := eq
        have mem := QuotientGroup.eq.mp translated
        exact QuotientGroup.eq.mpr mem
  have surj : Function.Surjective f := by
    intro q
    induction q using Quotient.inductionOn' with
    | _ x =>
      have mem : x.val ∈ (H : Set G) * K := by rw [← carrier]; exact x.property
      obtain ⟨h, hh, k, hk, eq⟩ := Set.mem_mul.mp mem
      refine ⟨((⟨h, hh⟩ : H) : H ⧸ K.subgroupOf H), QuotientGroup.eq.mpr ?_⟩
      change h⁻¹ * x.val ∈ K
      rw [← eq, inv_mul_cancel_left]
      exact hk
  exact Equiv.ofBijective f ⟨inj, surj⟩

-- W41. Both tower equalities use cardinal products.
theorem twoTowers (H K L : Subgroup G) (carrier : (L : Set G) = (H : Set G) * K) :
    Cardinal.mk (G ⧸ H) * Cardinal.mk (G ⧸ K) =
      Cardinal.mk (G ⧸ H ⊓ K) * Cardinal.mk (G ⧸ L) := by
  have kl : K ≤ L := by
    intro k hk
    change k ∈ (L : Set G)
    rw [carrier]
    exact Set.mem_mul.mpr ⟨1, H.one_mem, k, hk, one_mul _⟩
  have first := Index.towerByRefiningPartitions L K kl
  have same : (H ⊓ K).subgroupOf H = K.subgroupOf H := by
    ext x
    exact ⟨fun h => h.2, fun h => ⟨x.property, h⟩⟩
  have middle := Cardinal.mk_congr (diamond H K L carrier)
  have second := Index.towerByRefiningPartitions H (H ⊓ K) inf_le_left
  rw [first, ← middle, second, same, mul_comm (Cardinal.mk (G ⧸ L)), mul_assoc]

end Arche.Lessons.Cosets.CardinalIndices
