import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLingQuantityLearnedGleeb1.Copies
open Set

/-- All five meanings after substituting A ∩ B for B. Only A needs to be finite. -/
theorem certificate {E : Type*} (A B : Set E) (hA : A.Finite) :
    (¬ ∃ x ∈ A ∩ B, x ∉ A) ∧
    (A.ncard = (A ∩ B).ncard + 1 ↔ ∃! x, x ∈ A ∧ x ∉ B) ∧
    (A.ncard = (A ∩ B).ncard ↔ A ⊆ B) ∧
    (A ∩ B ⊆ A) ∧
    (A.ncard > (A ∩ B).ncard ↔ ∃ x ∈ A, x ∉ B) := by
  have h := ncard_inter_add_ncard_sdiff_eq_ncard A B hA
  refine ⟨fun ⟨_,hx,hn⟩ => hn hx.1, ?_, ?_, inter_subset_left, ?_⟩
  · rw [show A.ncard = (A ∩ B).ncard + 1 ↔ (A \ B).ncard = 1 by omega, ncard_eq_one]
    constructor
    · rintro ⟨x,hx⟩
      refine ⟨x,show x ∈ A \ B from hx.symm ▸ mem_singleton x, ?_⟩
      intro y hy
      exact mem_singleton_iff.mp (show y ∈ ({x} : Set E) by rw [← hx]; exact hy)
    · rintro ⟨x,hx,hu⟩
      refine ⟨x,?_⟩
      ext y
      exact ⟨fun hy => mem_singleton_iff.mpr (hu y hy),
        fun hy => (mem_singleton_iff.mp hy).symm ▸ hx⟩
  · rw [show A.ncard = (A ∩ B).ncard ↔ (A \ B).ncard = 0 by omega,
      ncard_eq_zero hA.sdiff, sdiff_eq_empty]
  · rw [show A.ncard > (A ∩ B).ncard ↔ 0 < (A \ B).ncard by omega, ncard_pos hA.sdiff]
    rfl

end Arche.Lessons.Astra.ClaimsDevLingQuantityLearnedGleeb1.Copies
