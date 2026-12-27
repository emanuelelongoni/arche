import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLingQuantityLearnedGleeb1.Reversal

variable {E : Type*}

def notAll (A B : Set E) : Prop := ∃ x ∈ A, x ∉ B
def notOnly (A B : Set E) : Prop := ∃ x ∈ B, x ∉ A

theorem certificate (E : Type*) :
    (∀ A B : Set E, notAll A B ↔ notAll A (A ∩ B)) ∧
    (Nonempty E → ¬ (∀ A B : Set E, notOnly A B ↔ notOnly A (A ∩ B))) ∧
    (∀ A B : Set E, notOnly A B ↔ notAll B A) := by
  refine ⟨fun A B => ?_, ?_, fun _ _ => Iff.rfl⟩
  · constructor
    · rintro ⟨x, hx, hn⟩
      exact ⟨x, hx, fun h => hn h.2⟩
    · rintro ⟨x, hx, hn⟩
      exact ⟨x, hx, fun h => hn ⟨hx, h⟩⟩
  · rintro ⟨x⟩ h
    obtain ⟨y, hy, hn⟩ := (h ∅ Set.univ).mp ⟨x, Set.mem_univ _, Set.notMem_empty _⟩
    exact hn hy.1

end Arche.Lessons.Astra.ClaimsDevLingQuantityLearnedGleeb1.Reversal
