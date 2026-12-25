import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.FinCases

set_option autoImplicit false

namespace Arche.Developments.TwentyFiveExchanges.Claim1

/-!
Certificate for the claim `m1` of `dev.grp.permutations.sign.twenty-five-exchanges`, stated in the
opening.

`Equiv.Perm.IsSwap g` says that `g` is the exchange of two different points. In a product the factor
on the right acts first. The three books are written `0, 1, 2` in place of `1, 2, 3`.
-/

open Equiv

/-- A product of an odd number of exchanges of points of a finite set is not the identity. -/
theorem odd_product_ne_one {X : Type*} [Finite X] [DecidableEq X] (l : List (Perm X))
    (hl : ∀ g ∈ l, g.IsSwap) (hodd : Odd l.length) : l.prod ≠ 1 := by
  have := Fintype.ofFinite X
  intro h
  have h1 := Perm.sign_prod_list_swap hl
  rw [h, Perm.sign_one, hodd.neg_one_pow] at h1
  exact absurd h1 (by decide)

/-- The claim `m1`. -/
theorem certificate :
    -- no product of an odd number of exchanges is the identity
    (∀ (X : Type*) [Finite X] [DecidableEq X] (l : List (Perm X)),
      (∀ g ∈ l, g.IsSwap) → Odd l.length → l.prod ≠ 1) ∧
    -- so 25 exchanges of eight books never lead back
    (∀ l : List (Perm (Fin 8)), (∀ g ∈ l, g.IsSwap) → l.length = 25 → l.prod ≠ 1) ∧
    -- four exchanges of three books that lead back; the first and the third are not repeated
    (∃ l : List (Perm (Fin 3)), l = [swap 0 1, swap 1 2, swap 0 1, swap 0 2] ∧
      (∀ g ∈ l, g.IsSwap) ∧ l.prod = 1 ∧ l.count (swap 0 2) = 1 ∧ l.count (swap 1 2) = 1) ∧
    -- the same permutation as one exchange and as a product of three
    (∃ l l' : List (Perm (Fin 3)), l = [swap 0 2] ∧ l' = [swap 0 1, swap 1 2, swap 0 1] ∧
      (∀ g ∈ l, g.IsSwap) ∧ (∀ g ∈ l', g.IsSwap) ∧ l.prod = l'.prod ∧
      l.length ≠ l'.length) := by
  have s01 : (swap (0 : Fin 3) 1).IsSwap := ⟨0, 1, by decide, rfl⟩
  have s12 : (swap (1 : Fin 3) 2).IsSwap := ⟨1, 2, by decide, rfl⟩
  have s02 : (swap (0 : Fin 3) 2).IsSwap := ⟨0, 2, by decide, rfl⟩
  refine ⟨fun X _ _ l => odd_product_ne_one l,
    fun l hl h => odd_product_ne_one l hl (by rw [h]; decide),
    ⟨_, rfl, ?_, by decide, by decide, by decide⟩, ⟨_, _, rfl, rfl, ?_, ?_, by decide, by decide⟩⟩
  · simp [s01, s12, s02]
  · simp [s02]
  · simp [s01, s12]

end Arche.Developments.TwentyFiveExchanges.Claim1
