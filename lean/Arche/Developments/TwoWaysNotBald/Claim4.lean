import Arche.Lessons.Descriptions

set_option autoImplicit false

namespace Arche.Developments.TwoWaysNotBald.Claim4

/-!
Certificate for the claim `m4` of `dev.phil.absent.denial.two-ways-not-bald`: the problem "The king of
France is the king of France".
-/

open Arche.Lessons.Descriptions

/-- It is not so that exactly one element is `F` if and only if no element is `F` or two different
elements are. -/
theorem not_exactlyOne_iff {M : Type*} (F : M → Prop) :
    ¬ ExactlyOne F ↔ (∀ x, ¬ F x) ∨ ∃ x y, F x ∧ F y ∧ x ≠ y := by
  constructor
  · intro h
    by_contra! h'
    obtain ⟨⟨x, hx⟩, h2⟩ := h'
    exact h ⟨x, hx, fun y hy => h2 y x hy hx⟩
  · rintro (h | ⟨x, y, hx, hy, hxy⟩)
    · exact fun ⟨x, hx, _⟩ => h x hx
    · exact not_exactlyOne_of_two hx hy hxy

/-- The claim `m4`. -/
theorem certificate {M : Type*} (F : M → Prop) :
    -- "the `F` is `F`" is true if and only if exactly one element is `F`
    (The F F ↔ ExactlyOne F) ∧
    -- it is false if no element is `F`, and if two different elements are
    ((∀ x, ¬ F x) → ¬ The F F) ∧
    ((∃ x y, F x ∧ F y ∧ x ≠ y) → ¬ The F F) := by
  have h : The F F ↔ ExactlyOne F := ⟨The.exactlyOne, fun ⟨x, hx, h⟩ => ⟨x, hx, h, hx⟩⟩
  rw [h]
  exact ⟨Iff.rfl, fun h => (not_exactlyOne_iff F).2 (.inl h),
    fun h => (not_exactlyOne_iff F).2 (.inr h)⟩

end Arche.Developments.TwoWaysNotBald.Claim4
