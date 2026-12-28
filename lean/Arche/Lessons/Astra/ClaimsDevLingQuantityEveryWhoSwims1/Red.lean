import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLingQuantityEveryWhoSwims1.Red

theorem certificate {E : Type*} (Q : Set E → Set E → Prop)
    (h : ∀ A B, Q A B ↔ Q A (A ∩ B)) (C A B : Set E) :
    Q (A ∩ C) B ↔ Q (A ∩ C) (A ∩ B) := by
  have same : (A ∩ C) ∩ (A ∩ B) = (A ∩ C) ∩ B := by
    ext x
    simp only [Set.mem_inter_iff]
    tauto
  have h' := h (A ∩ C) (A ∩ B)
  rw [same] at h'
  exact (h _ _).trans h'.symm

end Arche.Lessons.Astra.ClaimsDevLingQuantityEveryWhoSwims1.Red
