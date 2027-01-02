import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLogicObjectsEvidenceNameTheNumbers1.Boundary

open Set

theorem certificate (U V : Set ℝ) (hu : IsOpen U) (hv : IsOpen V)
    (dis : Disjoint V U) (greatest : ∀ W, IsOpen W → Disjoint W U → W ⊆ V) :
    V = interior Uᶜ ∧ U ∪ V = (frontier U)ᶜ ∧
      (U ∪ V = univ ↔ U = ∅ ∨ U = univ) := by
  have eq : V = interior Uᶜ := by
    apply le_antisymm
    · exact interior_maximal (subset_compl_iff_disjoint_right.mpr dis) hv
    · exact greatest _ isOpen_interior (subset_compl_iff_disjoint_right.mp interior_subset)
  have off : U ∪ V = (frontier U)ᶜ := by
    rw [frontier_eq_inter_compl_interior, hu.interior_eq, compl_inter, compl_compl,
      compl_compl, eq]
  exact ⟨eq, off, by rw [off, ← frontier_eq_empty_iff, ← compl_empty, compl_inj_iff]⟩

end Arche.Lessons.Astra.ClaimsDevLogicObjectsEvidenceNameTheNumbers1.Boundary
