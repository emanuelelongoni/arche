import Arche.Lessons.Solvable.MaximalNormalPrimeIndex
import Arche.Lessons.Catalogue.Sylow.NoSimpleGroupBelowSixty

namespace Arche.Lessons.Astra.ClassificationOrdersToAndCounting1.Census
open Subgroup Arche.Lessons.Solvable.MaximalNormalPrimeIndex
open Arche.Lessons.Catalogue.Sylow.NoSimpleGroupBelowSixty

theorem prime_index {G : Type*} [Group G] [Finite G]
    (h1 : 1 < Nat.card G) (h60 : Nat.card G < 60) :
    ∃ (M : Subgroup G) (_ : M.Normal), M.index.Prime ∧
      ∃ x : G, zpowers (QuotientGroup.mk' M x) = ⊤ ∧ orderOf (QuotientGroup.mk' M x) = M.index := by
  have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp h1
  obtain ⟨M, ⟨hn, proper⟩, maxOrder⟩ := Set.exists_max_image
    {N : Subgroup G | N.Normal ∧ N ≠ ⊤} (fun N => Nat.card N) (Set.toFinite _)
    ⟨⊥, inferInstance, bot_ne_top⟩
  have simple : IsSimpleGroup (G ⧸ M) := by
    apply isSimpleGroup_quotient
    refine ⟨hn,proper,fun L hL le => or_iff_not_imp_right.mpr fun h => ?_⟩
    exact (eq_of_le_of_card_ge le (maxOrder L ⟨hL,h⟩)).symm
  have small : Nat.card (G ⧸ M) < 60 :=
    (Nat.card_le_card_of_surjective _ (QuotientGroup.mk'_surjective M)).trans_lt h60
  obtain ⟨hp,cyc,_⟩ := order_by_order small
  obtain ⟨y,hy⟩ := IsCyclic.exists_generator (α := G ⧸ M)
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective M y
  exact ⟨M,hn,hp,x,top_unique (fun z _ => hy z),orderOf_eq_card_of_forall_mem_zpowers hy⟩

end Arche.Lessons.Astra.ClassificationOrdersToAndCounting1.Census
