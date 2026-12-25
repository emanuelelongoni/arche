import Arche.Lessons.First.W3Maps.KnownByMaps

set_option autoImplicit false

namespace Arche.Developments.AskTheIdentity.Claim7

open CategoryTheory

/-!
Certificate for the claim `m7` of `dev.cat.maps.known-by-maps.ask-the-identity`, stated in the answer to
"Maps out of a thing". In Lean `f ≫ g` is first `f`, then `g`, so the `g ∘ f` of the text.
-/

/-- Claim `m7`. In every category, bijections `σ X` from the arrows `A → X` to the arrows `B → X` that
respect composition are given by exactly one arrow `j : B → A`, namely `σ_A(1_A)`, and it is an isomorphism.
In a partially ordered set, if `a ≤ x` holds for the same `x` as `b ≤ x`, then `a = b`. -/
theorem certificate :
    (∀ {Ob : Type*} [Category Ob] (A B : Ob) (σ : ∀ X : Ob, (A ⟶ X) → (B ⟶ X)),
      (∀ X, Function.Bijective (σ X)) →
      (∀ (X Y : Ob) (h : X ⟶ Y) (x : A ⟶ X), σ Y (x ≫ h) = σ X x ≫ h) →
      IsIso (σ A (𝟙 A)) ∧
      ∀ j : B ⟶ A, (∀ (X : Ob) (x : A ⟶ X), σ X x = j ≫ x) ↔ j = σ A (𝟙 A)) ∧
    ∀ {P : Type*} [PartialOrder P] (a b : P), (∀ x, a ≤ x ↔ b ≤ x) → a = b := by
  refine ⟨fun {Ob} _ A B σ bij respects => ?_, fun a b h =>
    le_antisymm ((h b).2 le_rfl) ((h a).1 le_rfl)⟩
  obtain ⟨-, iso⟩ := Arche.Lessons.First.W3Maps.KnownByMaps.knownByMapsOut σ bij respects
  refine ⟨iso, fun j => ⟨fun h => ((h A (𝟙 A)).trans (Category.comp_id j)).symm, ?_⟩⟩
  rintro rfl X x
  rw [← respects, Category.id_comp]

end Arche.Developments.AskTheIdentity.Claim7
