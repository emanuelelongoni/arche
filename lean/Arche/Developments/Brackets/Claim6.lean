import Mathlib.SetTheory.Cardinal.Finite

set_option autoImplicit false

namespace Arche.Developments.Brackets.Claim6

/-!
Certificate for the claim `m6` of `dev.cat.families.regroup.brackets`, stated in the answer to "And the
arrows that go out?".
-/

/-- Claim `m6`. If `X`, `Y`, `W` have `2`, `3` and `2` elements, there are `64` maps from `X × Y` to `W`.
There are `4` maps from `X` to `W` and `8` from `Y` to `W`, and `32` pairs of such maps. -/
theorem certificate {X Y W : Type*} (hX : Nat.card X = 2) (hY : Nat.card Y = 3) (hW : Nat.card W = 2) :
    Nat.card (X × Y → W) = 64 ∧ Nat.card (X → W) = 4 ∧ Nat.card (Y → W) = 8 ∧
    Nat.card ((X → W) × (Y → W)) = 32 := by
  have : Finite X := Nat.finite_of_card_ne_zero (by omega)
  have : Finite Y := Nat.finite_of_card_ne_zero (by omega)
  simp only [Nat.card_fun, Nat.card_prod, hX, hY, hW]
  decide

end Arche.Developments.Brackets.Claim6
