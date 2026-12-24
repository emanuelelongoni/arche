import Mathlib
import Arche.Lessons.Cosets.IndexTwo

namespace Arche.Lessons.Cosets.Statements.IndexTwoNormal

open Arche.Lessons.Cosets.IndexTwo (chooseOutside indexTwoProper twoPointExhaustion indexTwoLeftExhaustion indexTwoLeftCosetIsComplement indexTwoRightCosetIsComplement)

open Subgroup MulOpposite
open scoped Pointwise

variable {G : Type*} [Group G]

/-- Source: grp.cosets.index-two-normal. -/
theorem indexTwoNormal (H : Subgroup G) (idx : H.index = 2) :
    (∀ a : G, a ∉ H → a • (H : Set G) = (H : Set G)ᶜ ∧
      op a • (H : Set G) = (H : Set G)ᶜ ∧
      Disjoint (H : Set G) (a • (H : Set G)) ∧ (H : Set G) ∪ a • (H : Set G) = Set.univ) ∧
    (Set.range (fun a : G => a • (H : Set G)) = {(H : Set G), (H : Set G)ᶜ} ∧
      Set.range (fun a : G => op a • (H : Set G)) = {(H : Set G), (H : Set G)ᶜ}) ∧
    H.Normal ∧ (∀ g : G, (fun h => g * h * g⁻¹) '' (H : Set G) = H) := by
  obtain ⟨a, ha⟩ := chooseOutside H (indexTwoProper H idx)
  refine ⟨?_, ⟨?_, ?_⟩, normal_of_index_eq_two idx, ?_⟩
  · intro a ha
    rw [indexTwoLeftCosetIsComplement H idx ha, indexTwoRightCosetIsComplement H idx ha]
    exact ⟨rfl, rfl, disjoint_compl_right, Set.union_compl_self _⟩
  · ext s
    constructor
    · rintro ⟨g, rfl⟩
      by_cases hg : g ∈ H
      · simp [leftCoset_mem_leftCoset H hg]
      · simp [indexTwoLeftCosetIsComplement H idx hg]
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rintro (rfl | rfl)
      · exact ⟨1, leftCoset_mem_leftCoset H H.one_mem⟩
      · exact ⟨a, indexTwoLeftCosetIsComplement H idx ha⟩
  · ext s
    constructor
    · rintro ⟨g, rfl⟩
      by_cases hg : g ∈ H
      · simp [rightCoset_mem_rightCoset H hg]
      · simp [indexTwoRightCosetIsComplement H idx hg]
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rintro (rfl | rfl)
      · exact ⟨1, rightCoset_mem_rightCoset H H.one_mem⟩
      · exact ⟨a, indexTwoRightCosetIsComplement H idx ha⟩
  · intro g
    have hn := normal_of_index_eq_two idx
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hn.conj_mem y hy g
    · intro hx
      exact ⟨g⁻¹ * x * g, by simpa using hn.conj_mem x hx g⁻¹, by group⟩

end Arche.Lessons.Cosets.Statements.IndexTwoNormal
