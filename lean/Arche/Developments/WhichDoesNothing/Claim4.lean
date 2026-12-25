import Arche.Lessons.First.W3Maps.Groupoids

set_option autoImplicit false

namespace Arche.Developments.WhichDoesNothing.Claim4

/-!
Certificate for the claim `m4` of `dev.cat.maps.isomorphisms-torsor.which-does-nothing`, stated in the
answer to the problem "Twelve arrows". `Arrows C` are all arrows of `C`, each with its two ends.
-/

open CategoryTheory
open Arche.Lessons.First.W3Maps.Groupoids

universe u v

/-- Claim `m4`. The two objects are `x` and `y`. In the first case there are arrows in both directions, in
the second there are none in either. -/
theorem certificate :
    (∀ (C : Type u) [Groupoid.{v} C] (x y : C), x ≠ y → Nat.card C = 2 → Nat.card (Arrows C) = 12 →
      (Nat.card (x ⟶ x) = 3 ∧ Nat.card (y ⟶ y) = 3 ∧ Nonempty (x ⟶ y) ∧ Nonempty (y ⟶ x)) ∨
      (Nat.card (x ⟶ x) + Nat.card (y ⟶ y) = 12 ∧ 1 ≤ Nat.card (x ⟶ x) ∧ 1 ≤ Nat.card (y ⟶ y) ∧
        IsEmpty (x ⟶ y) ∧ IsEmpty (y ⟶ x))) ∧
    (∃ (D : Type) (_ : Groupoid.{0} D) (x y : D), x ≠ y ∧ Nat.card D = 2 ∧ Nat.card (Arrows D) = 12 ∧
      Nat.card (x ⟶ x) = 3 ∧ Nat.card (y ⟶ y) = 3 ∧ Nonempty (x ⟶ y) ∧ Nonempty (y ⟶ x)) ∧
    ∀ p q : ℕ, 1 ≤ p → 1 ≤ q → p + q = 12 →
      ∃ (D : Type) (_ : Groupoid.{0} D) (x y : D), x ≠ y ∧ Nat.card D = 2 ∧ Nat.card (Arrows D) = 12 ∧
        Nat.card (x ⟶ x) = p ∧ Nat.card (y ⟶ y) = q ∧ IsEmpty (x ⟶ y) ∧ IsEmpty (y ⟶ x) := by
  refine ⟨fun C _ x y ne two count => ?_, ?_, fun p q hp hq sum => ?_⟩
  · rw [← card_aut, ← card_aut]
    rcases isEmpty_or_nonempty (x ⟶ y) with h | h
    · obtain ⟨a, b, c⟩ := (twelve two count ne).2 h
      exact .inr ⟨c, a, b, h, ⟨fun f => h.false (Groupoid.inv f)⟩⟩
    · obtain ⟨a, b⟩ := (twelve two count ne).1 h
      exact .inl ⟨a, b, h, h.map fun f => Groupoid.inv f⟩
  · obtain ⟨D, i, x, y, ne, two, count, h, hx, hy⟩ := connected_occurs
    exact ⟨D, i, x, y, ne, two, count, (card_aut x).symm.trans hx, (card_aut y).symm.trans hy, h,
      h.map fun f => Groupoid.inv f⟩
  · obtain ⟨D, i, x, y, ne, two, count, h, hx, hy⟩ := apart_occurs p q hp hq
    exact ⟨D, i, x, y, ne, two, count.trans sum, (card_aut x).symm.trans hx,
      (card_aut y).symm.trans hy, h, ⟨fun f => h.false (Groupoid.inv f)⟩⟩

end Arche.Developments.WhichDoesNothing.Claim4
