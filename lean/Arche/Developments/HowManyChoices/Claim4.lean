import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NoncommRing
import Mathlib.SetTheory.Cardinal.Finite

set_option autoImplicit false

namespace Arche.Developments.HowManyChoices.Claim4

/-!
Certificate for the claim `m4` of `dev.comb.tally.multinomial.how-many-choices`, stated in the section
"The same numbers in an old formula". A ring has a `1` and need not be commutative. In the words of
length `3` the letter `x` is `0` and the letter `y` is `1`.
-/

open Finset

/-- The claim `m4`. -/
theorem certificate :
    (∀ (R : Type*) [Ring R],
      -- one product for each word of length three
      (∀ x y : R, (x + y) ^ 3 =
        x * x * x + x * x * y + x * y * x + y * x * x + x * y * y + y * x * y + y * y * x +
          y * y * y) ∧
      (∀ A B : R, (A + B) ^ 2 = A * A + A * B + B * A + B * B) ∧
      -- if `AB ≠ BA`, the usual formula is false
      (∀ A B : R, A * B ≠ B * A → (A + B) ^ 2 ≠ A * A + 2 * (A * B) + B * B)) ∧
    -- there are such matrices
    (∃ A B : Matrix (Fin 2) (Fin 2) ℤ, A * B ≠ B * A) ∧
    -- the words of length 3 with exactly `j` letters `y`
    (∀ j : Fin 4, Nat.card {w : Fin 3 → Fin 2 // #{p | w p = 1} = j.val} = ![1, 3, 3, 1] j) := by
  refine ⟨fun R _ => ⟨fun x y => by noncomm_ring, fun A B => by noncomm_ring, fun A B h e => h ?_⟩,
    ⟨!![0, 1; 0, 0], !![0, 0; 1, 0], by decide⟩, fun j => ?_⟩
  · have e' : A * A + A * B + B * A + B * B = A * A + 2 * (A * B) + B * B := by
      rw [← e]; noncomm_ring
    have := sub_eq_zero.2 e'
    refine (sub_eq_zero.1 ?_).symm
    rw [← this]
    noncomm_ring
  · rw [Nat.card_eq_fintype_card]
    revert j
    decide

end Arche.Developments.HowManyChoices.Claim4
