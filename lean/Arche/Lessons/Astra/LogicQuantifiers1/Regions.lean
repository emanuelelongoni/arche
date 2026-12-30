import Arche.Lessons.Astra.LogicQuantifiers1.Shared
namespace Arche.Lessons.Astra.LogicQuantifiers1.Regions
open Arche.Lessons.Astra.LogicQuantifiers1.Shared

theorem regions {E : Type*} (Q : Set E → Set E → Prop) :
    (Conservative Q ↔ ∀ A B B' : Set E, A ∩ B = A ∩ B' → (Q A B ↔ Q A B')) ∧
    (Conservative Q ↔ ∃ R : Pair E → Prop, ∀ A B, Q A B ↔ R (parts A B)) ∧
    (Conservative Q → ∃! R : Pair E → Prop, ∀ A B, Q A B ↔ R (parts A B)) ∧
    (∀ R : Pair E → Prop, Conservative (fun A B => R (parts A B))) := by
  have represent (h : Conservative Q) : ∀ A B, Q A B ↔ readOff Q (parts A B) := by
    intro A B
    change Q A B ↔ fromParts (readOff Q) A B
    rw [recover Q (common _ h)]
  have eq (R : Pair E → Prop) (h : ∀ A B, Q A B ↔ R (parts A B)) : Q = fromParts R :=
    funext fun A => funext fun B => propext (h A B)
  refine ⟨⟨common Q, fun h => ?_⟩, ⟨fun h => ⟨_, represent h⟩, ?_⟩,
    fun h => ⟨_, represent h, ?_⟩, stable⟩
  · exact recover Q h ▸ stable (readOff Q)
  · rintro ⟨R, h⟩
    rw [eq R h]
    exact stable R
  · intro R hr
    rw [eq R hr, read_back]

end Arche.Lessons.Astra.LogicQuantifiers1.Regions
