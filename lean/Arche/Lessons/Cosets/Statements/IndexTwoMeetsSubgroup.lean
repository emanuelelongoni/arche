import Mathlib
import Arche.Lessons.Cosets.IndexTwo
import Arche.Lessons.Cosets.Statements.IndexTwoMeetsFiniteSubgroupProduct

namespace Arche.Lessons.Cosets.Statements.IndexTwoMeetsSubgroup

open Arche.Lessons.Cosets.IndexTwo (twoPointExhaustion indexTwoLeftExhaustion indexTwoLeftCosetIsComplement indexTwoRightCosetIsComplement productWithIndexTwoOutside)
open Arche.Lessons.Cosets.Statements.IndexTwoMeetsFiniteSubgroupProduct (cutIndex halfSize)

open Subgroup MulOpposite
open scoped Pointwise

variable {G : Type*} [Group G]

/-- Source: grp.cosets.index-two-meets-subgroup. -/
theorem indexTwoMeetsSubgroup (H K : Subgroup G) (idx : H.index = 2) :
    (H.relIndex K = 2 ↔ ¬ K ≤ H) ∧
    (H.relIndex K = 2 →
      (H.subgroupOf K).Normal ∧ (K : Set G) * (H : Set G) = Set.univ ∧
      (H : Set G) * (K : Set G) = Set.univ ∧
      (∀ k : K, k.val ∉ H → k • (H.subgroupOf K : Set K) = (H.subgroupOf K : Set K)ᶜ) ∧
      (∀ [Finite K], Nat.card (K ⊓ H : Subgroup G) * 2 = Nat.card K)) := by
  refine ⟨cutIndex H K idx, fun two => ?_⟩
  obtain ⟨k, hk, hn⟩ := not_le_iff_exists_mem_notMem.mp ((cutIndex H K idx).mp two)
  have products := productWithIndexTwoOutside H K idx hk hn
  exact ⟨normal_of_index_eq_two two, products.1, products.2,
    fun k hk => indexTwoLeftCosetIsComplement (H.subgroupOf K) two hk,
    (fun [Finite K] => halfSize H K two)⟩

end Arche.Lessons.Cosets.Statements.IndexTwoMeetsSubgroup
