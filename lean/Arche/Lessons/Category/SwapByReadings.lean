import Arche.Lessons.Category.PairCodes

/-! Smith 48 by way of Smith 47. In the prose, u ≫ p is written p ∘ u.
`Arche.ProductSwap.triangles` proves the same type from uniqueness directly. -/

set_option autoImplicit false

open CategoryTheory Arche.PairCodes

universe u v

namespace Arche.Lessons.Category.SwapByReadings

variable {C : Type u} [Category.{v} C] {X Y P Q : C}
    {p₁ : P ⟶ X} {p₂ : P ⟶ Y} {q₁ : Q ⟶ Y} {q₂ : Q ⟶ X}

/-- cat.products.crossed.proof-joint identifies both round trips by Theorem 47. -/
theorem swap (hp : Binary p₁ p₂) (hq : Binary q₁ q₂) :
    ∃ i : P ≅ Q, i.hom ≫ q₁ = p₂ ∧ i.hom ≫ q₂ = p₁ ∧
      i.inv ≫ p₁ = q₂ ∧ i.inv ≫ p₂ = q₁ ∧
      i.hom ≫ i.inv = 𝟙 P ∧ i.inv ≫ i.hom = 𝟙 Q := by
  -- Step 1. Pair the crossed projections in each receiving product.
  obtain ⟨f, ⟨fy, fx⟩, _⟩ := hq P p₂ p₁
  obtain ⟨g, ⟨gx, gy⟩, _⟩ := hp Q q₂ q₁
  -- Step 2. Compare the readings at P in the order X, Y.
  have readX : (f ≫ g) ≫ p₁ = 𝟙 P ≫ p₁ := by
    rw [Category.assoc, gx, fx, Category.id_comp]
  have readY : (f ≫ g) ≫ p₂ = 𝟙 P ≫ p₂ := by
    rw [Category.assoc, gy, fy, Category.id_comp]
  -- Step 3. Recognise the identity at P.
  have homeP : f ≫ g = 𝟙 P := sameReadings hp (f ≫ g) (𝟙 P) readX readY
  -- Step 4. Compare the readings at Q in the order Y, X.
  have readQY : (g ≫ f) ≫ q₁ = 𝟙 Q ≫ q₁ := by
    rw [Category.assoc, fy, gy, Category.id_comp]
  have readQX : (g ≫ f) ≫ q₂ = 𝟙 Q ≫ q₂ := by
    rw [Category.assoc, fx, gx, Category.id_comp]
  -- Step 5. Recognise the identity at Q and assemble the isomorphism.
  have homeQ : g ≫ f = 𝟙 Q := sameReadings hq (g ≫ f) (𝟙 Q) readQY readQX
  exact ⟨⟨f, g, homeP, homeQ⟩, fy, fx, gx, gy, homeP, homeQ⟩

end Arche.Lessons.Category.SwapByReadings
