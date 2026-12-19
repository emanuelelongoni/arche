import Arche.Lessons.Category.ProductSwap

open CategoryTheory Arche.PairCodes Arche.ProductSwap
universe u v
namespace Arche.Lessons.Category.JointlyMonic

set_option linter.dupNamespace false in
/-- cat.products.readings.solution, jointly-monic. -/
def JointlyMonic {C : Type u} [Category.{v} C] {P X Y : C}
    (p₁ : P ⟶ X) (p₂ : P ⟶ Y) : Prop :=
  ∀ (S : C) (a b : S ⟶ P), a ≫ p₁ = b ≫ p₁ → a ≫ p₂ = b ≫ p₂ → a = b

/-- cat.products.readings.solution, request, rival and unique in sameReadings,
then jointly-monic and the two failures of individual cancellation. -/
theorem projections_jointly_monic :
    (∀ {C : Type u} [Category.{v} C] {P X Y : C} {p₁ : P ⟶ X} {p₂ : P ⟶ Y},
      Binary p₁ p₂ → ∀ (S : C) (a b : S ⟶ P),
        a ≫ p₁ = b ≫ p₁ → a ≫ p₂ = b ≫ p₂ → a = b) ∧
    (∀ {C : Type u} [Category.{v} C] {P X Y : C} {p₁ : P ⟶ X} {p₂ : P ⟶ Y},
      Binary p₁ p₂ → JointlyMonic p₁ p₂) ∧
    Binary left right ∧ ¬ Mono left ∧ ¬ Mono right := by
  have readings {C : Type u} [Category.{v} C] {P X Y : C} {p₁ : P ⟶ X} {p₂ : P ⟶ Y}
      (h : Binary p₁ p₂) : JointlyMonic p₁ p₂ := fun _ a b => sameReadings h a b
  obtain ⟨prod, a, b, _, _, hl, ne⟩ := leftAlone
  obtain ⟨_, c, d, _, _, hr, diff⟩ := rightAlone
  exact ⟨@readings, @readings, prod, fun h => ne (h.right_cancellation a b hl),
    fun h => diff (h.right_cancellation c d hr)⟩

end Arche.Lessons.Category.JointlyMonic
