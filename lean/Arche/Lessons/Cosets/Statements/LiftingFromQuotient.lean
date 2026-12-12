import Mathlib

namespace Arche.Lessons.Cosets.Statements.LiftingFromQuotient

open Subgroup

variable {G : Type*} [Group G]

private theorem quotientNatPowerOneIff (N : Subgroup G) [N.Normal] (g : G) (k : ℕ) :
    (g : G ⧸ N) ^ k = 1 ↔ g ^ k ∈ N := by
  rw [← QuotientGroup.mk_pow]
  exact QuotientGroup.eq_one_iff _

private theorem quotientOrderDividesOriginalByPower (N : Subgroup G) [N.Normal] (g : G) :
    orderOf (g : G ⧸ N) ∣ orderOf g :=
  orderOf_map_dvd (QuotientGroup.mk' N) g

private theorem generateByLiftingGeneratorsAndKernel (N : Subgroup G) [N.Normal] (S T : Set G)
    (kernel : closure S = N)
    (quotient : closure (_root_.QuotientGroup.mk' N '' T) = ⊤) :
    closure (S ∪ T) = ⊤ := by
  let f := _root_.QuotientGroup.mk' N
  let L := closure (S ∪ T)
  have inclS : N ≤ L := kernel ▸ closure_mono Set.subset_union_left
  have inclT : closure T ≤ L := closure_mono Set.subset_union_right
  have mapT : (closure T).map f = closure (f '' T) := MonoidHom.map_closure f T
  apply top_unique
  intro g _
  have gmap : f g ∈ (closure T).map f := by rw [mapT, quotient]; exact mem_top _
  obtain ⟨w, hw, same⟩ := mem_map.mp gmap
  have kn : w⁻¹ * g ∈ N := (_root_.QuotientGroup.eq (s := N)).mp same
  have inL := L.mul_mem (inclT hw) (inclS kn)
  simpa only [mul_inv_cancel_left] using inL

private theorem periodicByLiftingPowerToKernel (N : Subgroup G) [N.Normal]
    (kernel : ∀ n : N, IsOfFinOrder n) (quotient : ∀ q : G ⧸ N, IsOfFinOrder q) (g : G) :
    IsOfFinOrder g := by
  let k := orderOf (g : G ⧸ N)
  have hk : 0 < k := orderOf_pos_iff.mpr (quotient _)
  have gk : g ^ k ∈ N := (quotientNatPowerOneIff N g k).mp (pow_orderOf_eq_one _)
  let gn : N := ⟨g ^ k, gk⟩
  let m := orderOf gn
  have hm : 0 < m := orderOf_pos_iff.mpr (kernel gn)
  have power : (g ^ k) ^ m = 1 := congrArg Subtype.val (pow_orderOf_eq_one gn)
  apply orderOf_pos_iff.mp
  apply Nat.pos_of_dvd_of_pos _ (Nat.mul_pos hk hm)
  apply orderOf_dvd_of_pow_eq_one
  rwa [pow_mul]

private theorem quotientOrderTimesOrderOfPower (N : Subgroup G) [N.Normal] (g : G)
    (finiteCoset : IsOfFinOrder (g : G ⧸ N)) :
    let k := orderOf (g : G ⧸ N)
    g ^ k ∈ N ∧ orderOf g = k * orderOf (g ^ k) := by
  intro k
  have hk : 0 < k := orderOf_pos_iff.mpr finiteCoset
  have div : k ∣ orderOf g := quotientOrderDividesOriginalByPower N g
  refine ⟨(quotientNatPowerOneIff N g k).mp (pow_orderOf_eq_one _), ?_⟩
  rw [orderOf_pow' g hk.ne', Nat.gcd_eq_right div, mul_comm, Nat.div_mul_cancel div]

private theorem finiteGenerationLiftsFromQuotient (N : Subgroup G) [N.Normal] [IsMulFG N]
    [IsMulFG (G ⧸ N)] : IsMulFG G := by
  obtain ⟨S, hs, hS⟩ := Subgroup.isMulFG_iff_finite.mp (inferInstance : IsMulFG N)
  obtain ⟨T, ht, hT⟩ := Group.isMulFG_iff_finite.mp (inferInstance : IsMulFG (G ⧸ N))
  let p := _root_.QuotientGroup.mk' N
  let rep : G ⧸ N → G := Function.surjInv (_root_.QuotientGroup.mk'_surjective N)
  have f : ∀ q, p (rep q) = q := Function.surjInv_eq (_root_.QuotientGroup.mk'_surjective N)
  have image : p '' (rep '' T) = T := by
    rw [Set.image_image]
    exact Set.image_congr (fun q _ => f q) |>.trans (Set.image_id T)
  exact Group.isMulFG_iff_finite.mpr ⟨S ∪ rep '' T, hs.union (ht.image _),
    generateByLiftingGeneratorsAndKernel N S (rep '' T) hS (image.symm ▸ hT)⟩

/-- Source: grp.cosets.lifting-from-quotient. -/
theorem liftingFromQuotient :
    (∀ H : Subgroup G, Finite H → Finite (G ⧸ H) →
      Finite G ∧ Nat.card G = Nat.card H * H.index) ∧
    (∀ (N : Subgroup G) [N.Normal],
      (Finite N → Finite (G ⧸ N) → Finite G ∧ Nat.card G = Nat.card N * Nat.card (G ⧸ N)) ∧
      (∀ S T : Set G, closure S = N → closure (QuotientGroup.mk' N '' T) = ⊤ →
        closure (S ∪ T) = ⊤) ∧
      (Group.FG N → Group.FG (G ⧸ N) → Group.FG G) ∧
      ((∀ n : N, IsOfFinOrder n) → (∀ q : G ⧸ N, IsOfFinOrder q) → ∀ g : G, IsOfFinOrder g) ∧
      (∀ g : G, IsOfFinOrder (g : G ⧸ N) → IsOfFinOrder g →
        let k := orderOf (g : G ⧸ N)
        g ^ k ∈ N ∧ orderOf g = k * orderOf (g ^ k))) := by
  have size (H : Subgroup G) (h : Finite H) (i : Finite (G ⧸ H)) :
      Finite G ∧ Nat.card G = Nat.card H * H.index := by
    let := h
    let := i
    exact ⟨Finite.of_equiv _ H.groupEquivQuotientProdSubgroup.symm, H.card_mul_index.symm⟩
  refine ⟨size, fun N _ => ⟨size N, generateByLiftingGeneratorsAndKernel N, ?_,
    periodicByLiftingPowerToKernel N, fun g h _ => quotientOrderTimesOrderOfPower N g h⟩⟩
  intro hN hQ
  let := hN
  let := hQ
  exact finiteGenerationLiftsFromQuotient N

end Arche.Lessons.Cosets.Statements.LiftingFromQuotient
