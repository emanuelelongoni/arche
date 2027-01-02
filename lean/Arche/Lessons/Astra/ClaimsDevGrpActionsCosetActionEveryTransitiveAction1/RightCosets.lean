import Mathlib.GroupTheory.Coset.Basic
import Mathlib.Data.Set.Card

namespace Arche.Lessons.Astra.ClaimsDevGrpActionsCosetActionEveryTransitiveAction1.RightCosets

open MulOpposite
open scoped Pointwise

/-- Here op a • H is the right coset Ha. Comparing representatives 1 and h
gives inclusion. Finiteness is needed only to turn it into equality. -/
theorem certificate {G : Type*} [Group G] [Finite G] (H : Subgroup G) (g : G) :
    (∀ a b : G, op a • (H : Set G) = op b • (H : Set G) →
      op (g * a) • (H : Set G) = op (g * b) • (H : Set G)) ↔
    (MulAut.conj g) '' (H : Set G) = (H : Set G) := by
  simp only [rightCoset_eq_iff]
  constructor
  · intro well
    apply (Set.toFinite _).eq_of_subset_of_encard_le
    · rintro _ ⟨h, hh, rfl⟩
      simpa [MulAut.conj_apply] using well 1 h (by simpa using hh)
    · exact ((MulAut.conj g).injective.injOn.encard_image).symm.le
  · intro eq a b h
    have mem : MulAut.conj g (b * a⁻¹) ∈ (H : Set G) := by
      exact eq ▸ (Set.mem_image_of_mem (MulAut.conj g) (show b * a⁻¹ ∈ (H : Set G) from h))
    simpa [MulAut.conj_apply, mul_assoc] using mem

end Arche.Lessons.Astra.ClaimsDevGrpActionsCosetActionEveryTransitiveAction1.RightCosets
