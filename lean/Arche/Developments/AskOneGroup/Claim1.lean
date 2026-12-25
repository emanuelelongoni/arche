import Arche.Lessons.First.W3Universal.Questions
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Perm

set_option autoImplicit false

namespace Arche.Developments.AskOneGroup.Claim1

/-!
Certificate for the claim `m1` of `dev.cat.universal.represented.ask-one-group`, stated in the opening and in
the section "The first pair". `S₃` is `Perm (Fin 3)`. `Z` is the group of the integers, written as
multiplication, and `num m` is the integer `m` in it.
-/

open Equiv
open Arche.Lessons.First.W3Natural.PowerMaps (Z num)
open Arche.Lessons.First.W3Universal.Questions (pairHom known_pair)

universe u

/-- The homomorphisms from `Z × Z` to `B` correspond to the commuting pairs in `B`: `h` belongs to the pair
`h(1, 0)`, `h(0, 1)`. -/
def homs (B : Type u) [Group B] : (Z.{u} × Z.{u} →* B) ≃ {p : B × B // p.1 * p.2 = p.2 * p.1} where
  toFun h := ⟨(h (num 1, num 0), h (num 0, num 1)), by rw [← map_mul, ← map_mul, mul_comm]⟩
  invFun p := pairHom p.1.1 p.1.2 p.2
  left_inv h := MonoidHom.ext fun z => (known_pair h rfl rfl z).symm
  right_inv p := Subtype.ext (Prod.ext
    (show p.1.1 ^ (1 : ℤ) * p.1.2 ^ (0 : ℤ) = p.1.1 by rw [zpow_one, zpow_zero, mul_one])
    (show p.1.1 ^ (0 : ℤ) * p.1.2 ^ (1 : ℤ) = p.1.2 by rw [zpow_one, zpow_zero, one_mul]))

/-- Claim `m1`. Of the 36 pairs of elements of `S₃` exactly 18 commute, there are exactly 18 homomorphisms
from `Z × Z` to `S₃`, and in every group `B` each commuting pair `(b, c)` is `(h(1, 0), h(0, 1))` for exactly
one homomorphism `h` from `Z × Z`. -/
theorem certificate :
    Nat.card (Perm (Fin 3) × Perm (Fin 3)) = 36 ∧
    Nat.card {p : Perm (Fin 3) × Perm (Fin 3) // p.1 * p.2 = p.2 * p.1} = 18 ∧
    Nat.card (Z.{0} × Z.{0} →* Perm (Fin 3)) = 18 ∧
    ∀ (B : Type u) [Group B] (b c : B), b * c = c * b →
      ∃! h : Z.{u} × Z.{u} →* B, h (num 1, num 0) = b ∧ h (num 0, num 1) = c := by
  have count : Nat.card {p : Perm (Fin 3) × Perm (Fin 3) // p.1 * p.2 = p.2 * p.1} = 18 := by
    rw [Nat.card_eq_fintype_card]
    decide
  refine ⟨?_, count, (Nat.card_congr (homs _)).trans count, fun B _ b c hbc => ?_⟩
  · rw [Nat.card_eq_fintype_card]
    decide
  · have e := (homs B).apply_symm_apply ⟨(b, c), hbc⟩
    refine ⟨(homs B).symm ⟨(b, c), hbc⟩, Prod.ext_iff.1 (congrArg Subtype.val e), fun h hh => ?_⟩
    exact (homs B).eq_symm_apply.2 (Subtype.ext (Prod.ext hh.1 hh.2))

end Arche.Developments.AskOneGroup.Claim1
