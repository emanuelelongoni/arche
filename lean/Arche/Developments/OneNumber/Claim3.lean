import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace Arche.Developments.OneNumber.Claim3

/-!
Certificate for the claim `m3` of `dev.cat.pairing.cantor.one-number-two-answers`, stated in the pause about
finite sets. `Nat.card X` is the number of elements of the finite set `X`.
-/

/-- The claim `m3`, by the argument of the text: a bijection forces `n² = n`. -/
theorem certificate (X : Type*) [Finite X] :
    (Nonempty (X ≃ X × X) ↔ Nat.card X ≤ 1) ∧
    (Nonempty (X ≃ X × X) ↔ Nat.card X ^ 2 = Nat.card X) := by
  have square : Nonempty (X ≃ X × X) → Nat.card X ^ 2 = Nat.card X := by
    rintro ⟨f⟩
    have h := Nat.card_congr f
    rw [Nat.card_prod] at h
    rw [sq, ← h]
  have small : Nat.card X ^ 2 = Nat.card X → Nat.card X ≤ 1 := fun h => by nlinarith
  have back : Nat.card X ≤ 1 → Nonempty (X ≃ X × X) := by
    intro h
    have := Finite.card_le_one_iff_subsingleton.1 h
    exact ⟨⟨fun x => (x, x), Prod.fst, fun _ => rfl, fun _ => Subsingleton.elim _ _⟩⟩
  exact ⟨⟨fun h => small (square h), back⟩, ⟨square, fun h => back (small h)⟩⟩

end Arche.Developments.OneNumber.Claim3
