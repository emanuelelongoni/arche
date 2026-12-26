import Arche.Lessons.Astra.ClassificationOrderCompleteness1.Shared

namespace Arche.Lessons.Astra.ClassificationOrderCompleteness1.Table

open Arche.Lessons.Astra.ClassificationOrderCompleteness1.Action Arche.Lessons.Products.SemidirectOrderTwelve

theorem classification {G : Type*} [Group G] (hG : Nat.card G = 12) (P : Sylow 2 G) :
    PairwiseDistinct ∧ (∀ Q : Sylow 2 G, IsCyclic P ↔ IsCyclic Q) ∧
    ((Nat.card (Sylow 3 G) = 4 ∧ ¬ IsCyclic P ∧ Nonempty (P ≃* V) ∧
      ¬ IsMulCommutative G ∧ Nonempty (G ≃* A)) ∨
    (Nat.card (Sylow 3 G) = 1 ∧
      ((IsCyclic P ∧ Nonempty (P ≃* C 4) ∧
        ((IsMulCommutative G ∧ Nonempty (G ≃* C 12)) ∨
        (¬ IsMulCommutative G ∧ Nonempty (G ≃* QuaternionGroup 3)))) ∨
      (¬ IsCyclic P ∧ Nonempty (P ≃* V) ∧
        ((IsMulCommutative G ∧ Nonempty (G ≃* C 6 × C 2)) ∨
        (¬ IsMulCommutative G ∧ Nonempty (G ≃* DihedralGroup 6))))))) := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  refine ⟨Tags.distinct,fun Q => (Sylow.equiv P Q).isCyclic,?_⟩
  rcases Action.certificate hG with ⟨h1,hn⟩|⟨h4,_,_,⟨f⟩,hp⟩
  · obtain ⟨N⟩ := Sylow.nonempty (p := 3) (G := G)
    have := hn N
    refine .inr ⟨h1,?_⟩
    by_cases h : IsCyclic P
    · exact .inl ⟨h,Shared.cyclicRow hG N P h⟩
    · exact .inr ⟨h,Shared.kleinRow hG N P h⟩
  · obtain ⟨e⟩ := (hp P).2.2.2
    have := model
    exact .inl ⟨h4,fun h => IsKleinFour.not_isCyclic (e.isCyclic.mp h),⟨e⟩,
      fun h => Tags.table.1.2.2.mp (isMulCommutative_iff.mp (f.isMulCommutative.mp h)),⟨f⟩⟩

end Arche.Lessons.Astra.ClassificationOrderCompleteness1.Table
