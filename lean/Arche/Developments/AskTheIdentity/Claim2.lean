import Arche.Lessons.First.W3Maps.KnownByMaps

set_option autoImplicit false

namespace Arche.Developments.AskTheIdentity.Claim2

open CategoryTheory Arche.Lessons.First.W3Maps.KnownByMaps

/-!
Certificate for the claim `m2` of `dev.cat.maps.known-by-maps.ask-the-identity`, stated in "An endless list
with one important line". In Lean `f ≫ g` is first `f`, then `g`, so the `g ∘ f` of the text.
-/

/-- Claim `m2`, for every category. If the maps `τ X` respect composition, then the value at `1_A` gives all
others; nothing else is asked of `τ`. If moreover each `τ X` is one-to-one and reaches everything, then
`τ_A(1_A)` is an isomorphism, and it is the only `j` with `τ_X(x) = j ∘ x` for all `X` and `x`. -/
theorem certificate {Ob : Type*} [Category Ob] (A B : Ob) (τ : ∀ X : Ob, (X ⟶ A) → (X ⟶ B))
    (respects : ∀ (X Y : Ob) (h : Y ⟶ X) (x : X ⟶ A), τ Y (h ≫ x) = h ≫ τ X x) :
    (∀ (X : Ob) (x : X ⟶ A), τ X x = x ≫ τ A (𝟙 A)) ∧
    ((∀ X, Function.Bijective (τ X)) →
      IsIso (τ A (𝟙 A)) ∧
      ∀ j : A ⟶ B, (∀ (X : Ob) (x : X ⟶ A), τ X x = x ≫ j) ↔ j = τ A (𝟙 A)) := by
  have decides := identityDecides (τ := τ) respects
  refine ⟨decides, fun bij => ⟨⟨twoSided respects (bij B).2 (bij A).1⟩, fun j => ⟨noOther j, ?_⟩⟩⟩
  rintro rfl
  exact decides

end Arche.Developments.AskTheIdentity.Claim2
