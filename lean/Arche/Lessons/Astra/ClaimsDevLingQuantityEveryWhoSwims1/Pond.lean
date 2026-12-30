import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLingQuantityEveryWhoSwims1.Pond

theorem certificate (E : Type*) :
    (∀ A B : Set E, (A ⊆ B ∧ A.Nonempty) ↔ (A ⊆ A ∩ B ∧ A.Nonempty)) ∧
    (∀ B : Set E, (∅ : Set E) ⊆ B) := by
  refine ⟨fun A B => ?_, fun B => Set.empty_subset B⟩
  exact ⟨fun h => ⟨fun _ hx => ⟨hx, h.1 hx⟩, h.2⟩,
    fun h => ⟨fun _ hx => (h.1 hx).2, h.2⟩⟩

end Arche.Lessons.Astra.ClaimsDevLingQuantityEveryWhoSwims1.Pond
