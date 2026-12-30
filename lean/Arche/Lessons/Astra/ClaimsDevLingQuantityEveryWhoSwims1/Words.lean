import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLingQuantityEveryWhoSwims1.Words

open Set

variable {E : Type*}

def every (A B : Set E) : Prop := A ⊆ B
def someOf (A B : Set E) : Prop := (A ∩ B).Nonempty
def noneOf (A B : Set E) : Prop := A ∩ B = ∅
def most (A B : Set E) : Prop := Cardinal.mk ↥(A \ B) < Cardinal.mk ↥(A ∩ B)
def onlyOf (A B : Set E) : Prop := B ⊆ A

/-- The membership test for "only" also covers an empty set of swimmers. -/
theorem certificate (E : Type*) :
    (∀ A B : Set E, every A B ↔ every A (A ∩ B)) ∧
    (∀ A B : Set E, someOf A B ↔ someOf A (A ∩ B)) ∧
    (∀ A B : Set E, noneOf A B ↔ noneOf A (A ∩ B)) ∧
    (∀ A B : Set E, most A B ↔ most A (A ∩ B)) ∧
    (∀ A B : Set E, onlyOf A (A ∩ B)) ∧
    (∀ A B : Set E, (∃ x ∈ B, x ∉ A) → ¬ onlyOf A B) ∧
    (∀ A B : Set E, B ⊆ A → onlyOf A B ∧ onlyOf A (A ∩ B)) ∧
    (Nonempty E → ¬ (∀ A B : Set E, onlyOf A B ↔ onlyOf A (A ∩ B))) := by
  have hi (A B : Set E) : A ∩ (A ∩ B) = A ∩ B := by ext x; simp
  have hd (A B : Set E) : A \ (A ∩ B) = A \ B := by
    ext x
    simp only [mem_sdiff, mem_inter_iff]
    tauto
  have taut (A B : Set E) : onlyOf A (A ∩ B) := inter_subset_left
  refine ⟨?_,?_,?_,?_,taut,?_,fun A B h => ⟨h,taut A B⟩,?_⟩
  · intro A B
    exact ⟨fun h _ ha => ⟨ha,h ha⟩,fun h _ ha => (h ha).2⟩
  · intro A B; unfold someOf; rw [hi]
  · intro A B; unfold noneOf; rw [hi]
  · intro A B; unfold most; rw [hi,hd]
  · rintro A B ⟨x,hx,hna⟩ h
    exact hna (h hx)
  · rintro ⟨x⟩ h
    have no : univ ⊆ (∅ : Set E) := (h ∅ univ).mpr (taut _ _)
    exact no (mem_univ x)

theorem only_fails (E : Type*) [h : Nonempty E] :
    ¬ (∀ A B : Set E, onlyOf A B ↔ onlyOf A (A ∩ B)) :=
  (certificate E).2.2.2.2.2.2.2 h

end Arche.Lessons.Astra.ClaimsDevLingQuantityEveryWhoSwims1.Words
