import Arche.Developments.ProductFormulaAmbiguity.Shared

set_option autoImplicit false

namespace Arche.Developments.ProductFormulaAmbiguity.Claim2

open Shared

/-!
Certificate for the claim `m2` of `dev.grp.cosets.product-formula.ambiguity`, stated in the section
"The count". As in the reading, `20 · 30 = |HK| · |H ∩ K|`, and `HK` is a set inside a group with 60
elements.
-/

/-- The claim `m2`. -/
theorem certificate (G : Type*) [Group G] (H K : Subgroup G) (hG : Nat.card G = 60)
    (hH : Nat.card H = 20) (hK : Nat.card K = 30) : 10 ≤ Nat.card ↥(H ⊓ K) := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have count := card_mul H K 1
  rw [meet_one, hH, hK] at count
  have inside : Nat.card {y : G | ∃ h ∈ H, ∃ k ∈ K, y = h * 1 * k} ≤ 60 :=
    hG ▸ Nat.card_le_card_of_injective _ Subtype.val_injective
  have := Nat.mul_le_mul_right (Nat.card ↥(H ⊓ K)) inside
  omega

end Arche.Developments.ProductFormulaAmbiguity.Claim2
