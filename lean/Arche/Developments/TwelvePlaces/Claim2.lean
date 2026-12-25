import Arche.Lessons.Category.ProductExamples

set_option autoImplicit false

namespace Arche.Developments.TwelvePlaces.Claim2

/-!
Certificate for the claim `m2` of `dev.cat.product-examples.slice.twelve-places`, stated in the pause "Why is
the order of the dictionary not the right one here?" and before it. `Componentwise r s` is the entrywise
order on pairs, and `Mono r s f` says that `f` keeps the order.
-/

open Arche.Lessons.Category.StructuredCategories (Mono)
open Arche.Lessons.Category.ProductExamples (Componentwise)

/-- The order of a dictionary: by the first entry, and by the second only if the first ones agree. -/
def Dictionary (p q : ℤ × ℤ) : Prop := p.1 < q.1 ∨ p.1 = q.1 ∧ p.2 ≤ q.2

/-- The entrywise order on the pairs of integers. -/
def Entrywise : ℤ × ℤ → ℤ × ℤ → Prop := Componentwise (· ≤ ·) (· ≤ ·)

/-- Claim `m2`. In the order of the dictionary `(0, 1)` comes before `(1, 0)`, and so the second projection
does not keep it. The first one does. In the entrywise order neither of these two pairs comes before the
other, and both projections keep it. -/
theorem certificate :
    (Dictionary (0, 1) (1, 0) ∧ ¬ Mono Dictionary (· ≤ ·) Prod.snd ∧ Mono Dictionary (· ≤ ·) Prod.fst) ∧
    (∀ x y x' y' : ℤ, Entrywise (x, y) (x', y') ↔ x ≤ x' ∧ y ≤ y') ∧
    (¬ Entrywise (0, 1) (1, 0) ∧ ¬ Entrywise (1, 0) (0, 1)) ∧
    Mono Entrywise (· ≤ ·) Prod.fst ∧ Mono Entrywise (· ≤ ·) Prod.snd := by
  have before : Dictionary (0, 1) (1, 0) := Or.inl (by decide)
  refine ⟨⟨before, fun h => absurd (h _ _ before) (by decide), fun a b h => ?_⟩, fun _ _ _ _ => Iff.rfl,
    ⟨fun h => absurd h.2 (by decide), fun h => absurd h.1 (by decide)⟩, fun _ _ h => h.1, fun _ _ h => h.2⟩
  rcases h with h | h
  · exact h.le
  · exact h.1.le

end Arche.Developments.TwelvePlaces.Claim2
