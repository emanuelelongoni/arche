import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLingQuantityEveryWhoSwims2.Only

theorem one_agreement {E : Type*} (A B : Set E) :
    (B ⊆ A ∧ A ∩ B ⊆ A → ¬ ∃ x ∈ B, x ∉ A) ∧
    (B ⊆ A ↔ ¬ ∃ x ∈ B, x ∉ A) ∧
    A ∩ B ⊆ A ∧
    (Nonempty E → ∃ F S : Set E, ¬ S ⊆ F ∧ F ∩ S ⊆ F) := by
  refine ⟨fun h ⟨_, hx, hn⟩ => hn (h.1 hx), ?_, Set.inter_subset_left, ?_⟩
  · exact ⟨fun h ⟨_, hx, hn⟩ => hn (h hx),
      fun h x hx => Classical.byContradiction fun hn => h ⟨x, hx, hn⟩⟩
  · rintro ⟨x⟩
    exact ⟨∅, Set.univ, fun h => Set.notMem_empty x (h (Set.mem_univ x)), Set.inter_subset_left⟩

end Arche.Lessons.Astra.ClaimsDevLingQuantityEveryWhoSwims2.Only
