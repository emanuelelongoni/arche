import Arche.Lessons.Astra.ClaimsDevFldSymmetryLargerBaseWhatIsLeft1.Shared
import Arche.Developments.WhatIsLeft.Claim1

open IntermediateField
open Complex (I)
open Arche.Lessons.Astra.ClaimsDevFldSymmetryLargerBaseWhatIsLeft1.Shared
namespace Arche.Lessons.Astra.ClaimsDevFldSymmetryLargerBaseWhatIsLeft1.RealBase

lemma replace (c : ℝ) (hc : 0 < c) (h4 : c^4 = 2)
    (S : Set ℂ) (hs : S ⊆ core c ∪ {b,d}) :
    big c ⊓ adjoin ℚ (S ∪ Set.range Complex.ofReal) =
    big c ⊓ adjoin ℚ (S ∪ {(c : ℂ), b}) := by
  let E := adjoin ℚ (S ∪ Set.range Complex.ofReal)
  let B := adjoin ℚ (S ∪ {(c : ℂ), b})
  have hB : B ≤ E := by
    apply adjoin_le_iff.mpr
    apply Set.Subset.trans _ (subset_adjoin _ _)
    exact Set.union_subset_union_right _ (by
      simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
      exact ⟨⟨c, rfl⟩, ⟨Real.sqrt 3, rfl⟩⟩)
  apply le_antisymm _ (inf_le_inf_left _ hB)
  have hC : (c : ℂ) ∈ B := subset_adjoin _ _ (by simp)
  by_cases hi : I ∈ B
  · exact le_inf inf_le_left (inf_le_left.trans (adjoin_le_iff.mpr (by
      simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
      exact ⟨hC, hi⟩)))
  have hiS : I ∉ S := fun h => hi (subset_adjoin _ _ (Or.inl h))
  have hic : I * c ∉ S := by
    intro h
    have hm : I * c ∈ B := subset_adjoin _ _ (Or.inl h)
    have hn : (c : ℂ) ≠ 0 := by positivity
    exact hi (by simpa [hn] using div_mem hm hC)
  let R : K := (Complex.ofRealAm.restrictScalars ℚ).fieldRange
  have hR : E ≤ R := by
    apply adjoin_le_iff.mpr
    rintro x (hx | ⟨r,rfl⟩)
    · have ht := hs hx
      simp only [core, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at ht
      rcases ht with (rfl | rfl | rfl | rfl) | rfl | rfl
      · exact ⟨Real.sqrt 2,rfl⟩
      · exact (hiS hx).elim
      · exact ⟨c,rfl⟩
      · exact (hic hx).elim
      · exact ⟨Real.sqrt 3,rfl⟩
      · exact ⟨Real.sqrt 6,rfl⟩
    · exact ⟨r,rfl⟩
  rintro x ⟨hl,he⟩
  obtain ⟨r,hr⟩ := hR he
  have hr' : (r : ℂ) = x := hr
  exact ⟨hl, (show ℚ⟮(c : ℂ)⟯ ≤ B from adjoin_simple_le_iff.mpr hC)
    (Arche.Developments.WhatIsLeft.Claim1.real_part h4 hl (by rw [← hr']; simp))⟩

end Arche.Lessons.Astra.ClaimsDevFldSymmetryLargerBaseWhatIsLeft1.RealBase
