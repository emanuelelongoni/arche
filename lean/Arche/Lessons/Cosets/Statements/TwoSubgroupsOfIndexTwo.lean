import Mathlib
import Arche.Lessons.Cosets.IndexTwo
import Arche.Lessons.Cosets.Statements.IndexTwoMeetsFiniteSubgroupProduct

namespace Arche.Lessons.Cosets.Statements.TwoSubgroupsOfIndexTwo

open Arche.Lessons.Cosets.IndexTwo (indexTwoParityMap chooseOutside indexTwoProper ParitySign signMinus signsExhaust signsDistinct signMinusSquare indexTwoParityMapOneIff indexTwoParityMapMinusIff indexTwoParityMapKernel indexTwoParityMapSurjective ontoSignKernelIndexByTwoCosets ontoSignIsKernelParity twoPointExhaustion indexTwoLeftExhaustion distinctIndexTwoIncomparable indexTwoThirdParity indexTwoThirdSubgroup indexTwoThirdMembers parityPairSameCoset parityPairSameMembership indexTwoThirdHasIndexAndIsDifferent indexTwoContainingSubgroupAsTwoCosets indexTwoThirdOnlyOtherOverIntersection indexTwoOutsideIntersectionInExactlyOne)
open Arche.Lessons.Cosets.Statements.IndexTwoMeetsFiniteSubgroupProduct (cutIndex)

open Subgroup MulOpposite
open scoped Pointwise

variable {G : Type*} [Group G]

private theorem indexTwoFourCosetsByParity (H K : Subgroup G) (hh : H.index = 2) (hk : K.index = 2)
    (different : H ≠ K) :
    H.relIndex K = 2 ∧ K.relIndex H = 2 ∧ (H ⊓ K).index = 4 ∧
      ∃ x ∈ K, ∃ y ∈ H, x ∉ H ∧ y ∉ K ∧
        x • (↑(H ⊓ K) : Set G) = (K : Set G) \ H ∧
        y • (↑(H ⊓ K) : Set G) = (H : Set G) \ K ∧
        (x*y) • (↑(H ⊓ K) : Set G) = ((H : Set G) ∪ K)ᶜ := by
  have hn := distinctIndexTwoIncomparable H K hh hk different
  have kn := distinctIndexTwoIncomparable K H hk hh different.symm
  have krel := (cutIndex H K hh).mpr kn
  have hrel := (cutIndex K H hk).mpr hn
  have tower := relIndex_mul_index (inf_le_left : H ⊓ K ≤ H)
  rw [inf_relIndex_left, hrel, hh] at tower
  obtain ⟨x, xK, xH⟩ := (not_le_iff_exists_mem_notMem).mp kn
  obtain ⟨y, yH, yK⟩ := (not_le_iff_exists_mem_notMem).mp hn
  have xyH : x*y ∉ H := fun m => xH ((mul_mem_iff_of_index_two hh).mp m |>.mpr yH)
  have xyK : x*y ∉ K := fun m => yK ((mul_mem_iff_of_index_two hk).mp m |>.mp xK)
  refine ⟨krel, hrel, tower.symm, x, xK, y, yH, xH, yK, ?_, ?_, ?_⟩
  · ext z
    rw [parityPairSameCoset H K hh hk, parityPairSameMembership H hh, parityPairSameMembership K hk]
    simp [xK, xH, and_comm]
  · ext z
    rw [parityPairSameCoset H K hh hk, parityPairSameMembership H hh, parityPairSameMembership K hk]
    simp [yH, yK]
  · ext z
    rw [parityPairSameCoset H K hh hk, parityPairSameMembership H hh, parityPairSameMembership K hk]
    simp [xyH, xyK]

/-- Source: grp.cosets.two-subgroups-of-index-two. -/
theorem twoSubgroupsOfIndexTwo (H K : Subgroup G) (hh : H.index = 2) (hk : K.index = 2)
    (different : H ≠ K) :
    let D := H ⊓ K
    (¬ H ≤ K) ∧ (¬ K ≤ H) ∧ K.relIndex H = 2 ∧ H.relIndex K = 2 ∧ D.index = 4 ∧
    (Set.range (fun g : G => g • (D : Set G)) =
      {(D : Set G), (H : Set G) \ K, (K : Set G) \ H, ((H : Set G) ∪ K)ᶜ}) ∧
    ∃ (L : Subgroup G) (hl : L.index = 2),
      (L : Set G) = (D : Set G) ∪ ((H : Set G) ∪ K)ᶜ ∧ L ≠ H ∧ L ≠ K ∧
      (∀ g, indexTwoParityMap L hl g = indexTwoParityMap H hh g * indexTwoParityMap K hk g) ∧
      (∀ M : Subgroup G, M.index = 2 ∧ D ≤ M ↔ M = H ∨ M = K ∨ M = L) ∧
      (∀ g : G, g ∉ D →
        (g ∈ H ∧ g ∉ K ∧ g ∉ L) ∨ (g ∉ H ∧ g ∈ K ∧ g ∉ L) ∨
          (g ∉ H ∧ g ∉ K ∧ g ∈ L)) := by
  obtain ⟨kr, hr, di, x, xK, y, yH, xH, yK, xSet, ySet, xySet⟩ :=
    indexTwoFourCosetsByParity H K hh hk different
  obtain ⟨li, lh, lk, hl, parity⟩ := indexTwoThirdHasIndexAndIsDifferent H K hh hk different
  refine ⟨distinctIndexTwoIncomparable H K hh hk different,
    distinctIndexTwoIncomparable K H hk hh different.symm, hr, kr, di, ?_,
    indexTwoThirdSubgroup H K hh hk, hl, ?_, lh, lk, ?_, ?_, ?_⟩
  · ext s
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨g, rfl⟩
      have same (a : G) (hH : (g ∈ H ↔ a ∈ H)) (hK : (g ∈ K ↔ a ∈ K)) :
          g • (↑(H ⊓ K) : Set G) = a • (↑(H ⊓ K) : Set G) := by
        ext t
        simp only [parityPairSameCoset H K hh hk, parityPairSameMembership]
        tauto
      by_cases gH : g ∈ H <;> by_cases gK : g ∈ K
      · left
        exact leftCoset_mem_leftCoset _ ⟨gH, gK⟩
      · exact Or.inr (Or.inl ((same y (by simp [gH, yH]) (by simp [gK, yK])).trans ySet))
      · exact Or.inr (Or.inr (Or.inl ((same x (by simp [gH, xH]) (by simp [gK, xK])).trans xSet)))
      · have xyH : x*y ∉ H := fun m => xH ((mul_mem_iff_of_index_two hh).mp m |>.mpr yH)
        have xyK : x*y ∉ K := fun m => yK ((mul_mem_iff_of_index_two hk).mp m |>.mp xK)
        exact Or.inr (Or.inr (Or.inr ((same (x*y) (by simp [gH, xyH]) (by simp [gK, xyK])).trans xySet)))
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨1, leftCoset_mem_leftCoset _ (one_mem _)⟩
      · exact ⟨y, ySet⟩
      · exact ⟨x, xSet⟩
      · exact ⟨x*y, xySet⟩
  · ext g
    change g ∈ indexTwoThirdSubgroup H K hh hk ↔ (g ∈ H ∧ g ∈ K) ∨ ¬ (g ∈ H ∨ g ∈ K)
    rw [indexTwoThirdMembers]
    tauto
  · intro g
    rw [parity]
    rfl
  · intro M
    constructor
    · rintro ⟨hm, inc⟩
      exact indexTwoThirdOnlyOtherOverIntersection H K M hh hk hm different inc
    · rintro (rfl | rfl | rfl)
      · exact ⟨hh, inf_le_left⟩
      · exact ⟨hk, inf_le_right⟩
      · exact ⟨li, fun _ h => (indexTwoThirdMembers H K hh hk _).mpr ⟨fun _ => h.2, fun _ => h.1⟩⟩
  · exact indexTwoOutsideIntersectionInExactlyOne H K hh hk

end Arche.Lessons.Cosets.Statements.TwoSubgroupsOfIndexTwo
