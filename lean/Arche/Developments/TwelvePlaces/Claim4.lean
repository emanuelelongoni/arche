import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fin.VecNotation

set_option autoImplicit false

namespace Arche.Developments.TwelvePlaces.Claim4

/-!
Certificate for the claim `m4` of `dev.cat.product-examples.slice.twelve-places`, stated in "Where both must
agree on something". `A` is the set of the left gloves, `B` that of the right ones, and `f`, `g` give the
colours.
-/

/-- If only two colours occur among the left gloves, a matching pair is a red pair or a blue pair. -/
def byColour {A B X : Type*} (f : A → X) (g : B → X) {red blue : X} (ne : red ≠ blue)
    (all : ∀ a, f a = red ∨ f a = blue) [DecidableEq X] :
    {z : A × B // f z.1 = g z.2} ≃
      ({a // f a = red} × {b // g b = red}) ⊕ ({a // f a = blue} × {b // g b = blue}) where
  toFun z := if h : f z.1.1 = red then .inl (⟨z.1.1, h⟩, ⟨z.1.2, z.2.symm.trans h⟩)
    else
      have h' := (all z.1.1).resolve_left h
      .inr (⟨z.1.1, h'⟩, ⟨z.1.2, z.2.symm.trans h'⟩)
  invFun
    | .inl z => ⟨(z.1.1, z.2.1), z.1.2.trans z.2.2.symm⟩
    | .inr z => ⟨(z.1.1, z.2.1), z.1.2.trans z.2.2.symm⟩
  left_inv z := by
    by_cases h : f z.1.1 = red <;> simp [h]
  right_inv z := by
    rcases z with ⟨⟨a, ha⟩, b⟩ | ⟨⟨a, ha⟩, b⟩
    · simp [ha]
    · have : f a ≠ red := fun h => ne (h.symm.trans ha)
      simp [this]

/-- If all elements have one of two colours, there are as many as there are of the two colours together. -/
theorem total {A X : Type*} (f : A → X) {red blue : X} (ne : red ≠ blue)
    (all : ∀ a, f a = red ∨ f a = blue) {m n : ℕ} (hm : Nat.card {a // f a = red} = m + 1)
    (hn : Nat.card {a // f a = blue} = n + 1) : Nat.card A = m + 1 + (n + 1) := by
  classical
  have : Finite {a // f a = red} := Nat.finite_of_card_ne_zero (by omega)
  have : Finite {a // f a = blue} := Nat.finite_of_card_ne_zero (by omega)
  have other : ∀ a, ¬ f a = red ↔ f a = blue := fun a =>
    ⟨(all a).resolve_left, fun h h' => ne (h'.symm.trans h)⟩
  rw [← Nat.card_congr (Equiv.sumCompl fun a => f a = red),
    Nat.card_congr (Equiv.sumCongr (Equiv.refl _) (Equiv.subtypeEquivRight other)), Nat.card_sum, hm, hn]

/-- Claim `m4`, for all sets of gloves with these numbers. There are `8` red pairs and `3` blue ones, `11`
matching pairs in all, out of `25` pairs. The last line shows such gloves. -/
theorem certificate :
    (∀ {A B X : Type*} (f : A → X) (g : B → X) {red blue : X}, red ≠ blue →
      (∀ a, f a = red ∨ f a = blue) → (∀ b, g b = red ∨ g b = blue) →
      Nat.card {a // f a = red} = 2 → Nat.card {a // f a = blue} = 3 →
      Nat.card {b // g b = red} = 4 → Nat.card {b // g b = blue} = 1 →
      Nat.card ({a // f a = red} × {b // g b = red}) = 8 ∧
      Nat.card ({a // f a = blue} × {b // g b = blue}) = 3 ∧
      Nat.card {z : A × B // f z.1 = g z.2} = 11 ∧ Nat.card (A × B) = 25) ∧
    ∃ f g : Fin 5 → Bool, Nat.card {a // f a = true} = 2 ∧ Nat.card {a // f a = false} = 3 ∧
      Nat.card {b // g b = true} = 4 ∧ Nat.card {b // g b = false} = 1 := by
  constructor
  · intro A B X f g red blue ne hf hg two three four one
    classical
    have : Finite {a // f a = red} := Nat.finite_of_card_ne_zero (by omega)
    have : Finite {a // f a = blue} := Nat.finite_of_card_ne_zero (by omega)
    have : Finite {b // g b = red} := Nat.finite_of_card_ne_zero (by omega)
    have : Finite {b // g b = blue} := Nat.finite_of_card_ne_zero (by omega)
    have eight : Nat.card ({a // f a = red} × {b // g b = red}) = 8 := by rw [Nat.card_prod, two, four]
    have rest : Nat.card ({a // f a = blue} × {b // g b = blue}) = 3 := by rw [Nat.card_prod, three, one]
    refine ⟨eight, rest, ?_, ?_⟩
    · rw [Nat.card_congr (byColour f g ne hf), Nat.card_sum, eight, rest]
    · rw [Nat.card_prod, total f ne hf two three, total g ne hg four one]
  · refine ⟨![true, true, false, false, false], ![true, true, true, true, false], ?_⟩
    simp only [Nat.card_eq_fintype_card]
    decide

end Arche.Developments.TwelvePlaces.Claim4
