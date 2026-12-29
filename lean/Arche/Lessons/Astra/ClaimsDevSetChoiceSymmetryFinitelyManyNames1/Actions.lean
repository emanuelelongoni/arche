import Mathlib.GroupTheory.PGroup

namespace Arche.Lessons.Astra.ClaimsDevSetChoiceSymmetryFinitelyManyNames1.Actions

open MulAction

theorem odd_fixed {G X : Type*} [CommGroup G] [MulAction G X] [Finite X]
    (exponent : ∀ g : G, g ^ 2 = 1) (odd : Odd (Nat.card X)) :
    ∃ x : X, ∀ g : G, g • x = x := by
  have hp : IsPGroup 2 G := fun g => ⟨1, by simpa using exponent g⟩
  have hm := hp.card_modEq_card_fixedPoints X
  have hcard : Nat.card (fixedPoints G X) ≠ 0 := by
    intro he
    rw [he] at hm
    have ho := Nat.odd_iff.mp odd
    unfold Nat.ModEq at hm
    omega
  obtain ⟨x⟩ := (Nat.card_ne_zero.mp hcard).1
  exact ⟨x, mem_fixedPoints.mp x.property⟩

theorem two_fixed {G X : Type*} [CommGroup G] [MulAction G X] [Finite X]
    (exponent : ∀ g : G, g ^ 3 = 1) (two : Nat.card X = 2) :
    ∀ x : X, ∀ g : G, g • x = x := by
  have hp : IsPGroup 3 G := fun g => ⟨1, by simpa using exponent g⟩
  have hm := hp.card_modEq_card_fixedPoints X
  have hi : Function.Injective (Subtype.val : fixedPoints G X → X) := Subtype.val_injective
  have hle : Nat.card (fixedPoints G X) ≤ Nat.card X :=
    Nat.card_le_card_of_injective (Subtype.val : fixedPoints G X → X) hi
  have he : Nat.card (fixedPoints G X) = Nat.card X := by
    rw [two] at hle hm ⊢
    unfold Nat.ModEq at hm
    omega
  have hs := ((Nat.bijective_iff_injective_and_card
    (Subtype.val : fixedPoints G X → X)).mpr ⟨hi, he⟩).2
  intro x
  obtain ⟨y, rfl⟩ := hs x
  exact mem_fixedPoints.mp y.property

end Arche.Lessons.Astra.ClaimsDevSetChoiceSymmetryFinitelyManyNames1.Actions
