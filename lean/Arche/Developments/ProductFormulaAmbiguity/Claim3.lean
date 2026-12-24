import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.Coset.Card

set_option autoImplicit false

namespace Arche.Developments.ProductFormulaAmbiguity.Claim3

open Pointwise

/-!
Certificate for the claim `m3` of `dev.grp.cosets.product-formula.ambiguity`, stated in the note on
`HK` in the section "The count".

`S₃` is `Equiv.Perm (Fin 3)`, with the letters 1, 2, 3 written `0, 1, 2` and products taken from
right to left; so `(1 2)` is `swap 0 1` and `(1 3)` is `swap 0 2`. That the product set is not a
subgroup follows from Lagrange's theorem, as in the reading.
-/

/-- The symmetric group on three letters. -/
abbrev S3 := Equiv.Perm (Fin 3)

/-- The subgroup `{e, (1 2)}`. -/
def H : Subgroup S3 where
  carrier := {1, Equiv.swap 0 1}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro x y (rfl | rfl) (rfl | rfl)
    exacts [Or.inl rfl, Or.inr rfl, Or.inr rfl, Or.inl (by decide)]
  inv_mem' := by
    rintro x (rfl | rfl)
    exacts [Or.inl rfl, Or.inr rfl]

/-- The subgroup `{e, (1 3)}`. -/
def K : Subgroup S3 where
  carrier := {1, Equiv.swap 0 2}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro x y (rfl | rfl) (rfl | rfl)
    exacts [Or.inl rfl, Or.inr rfl, Or.inr rfl, Or.inl (by decide)]
  inv_mem' := by
    rintro x (rfl | rfl)
    exacts [Or.inl rfl, Or.inr rfl]

/-- The four products. -/
theorem card_products :
    (({1, Equiv.swap 0 1} : Set S3) * ({1, Equiv.swap 0 2} : Set S3)).ncard = 4 := by
  have e : ({1, Equiv.swap 0 1} : Set S3) * ({1, Equiv.swap 0 2} : Set S3) =
      ((({1, Equiv.swap 0 1} : Finset S3) ×ˢ ({1, Equiv.swap 0 2} : Finset S3)).image
        fun p => p.1 * p.2 : Finset S3) := by
    ext x
    simp only [Set.mem_mul, Finset.coe_image, Set.mem_image, SetLike.mem_coe, Finset.mem_product,
      Finset.mem_insert, Finset.mem_singleton, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.exists,
      and_assoc, exists_and_left]
  rw [e, Set.ncard_coe_finset]
  decide

/-- The claim `m3`. -/
theorem certificate :
    -- the two sets are subgroups
    (∃ H : Subgroup S3, (H : Set S3) = {1, Equiv.swap 0 1}) ∧
    (∃ K : Subgroup S3, (K : Set S3) = {1, Equiv.swap 0 2}) ∧
    -- the set of the products has four elements
    (({1, Equiv.swap 0 1} : Set S3) * ({1, Equiv.swap 0 2} : Set S3)).ncard = 4 ∧
    -- the order of the group is 6, which 4 does not divide, and the set is not a subgroup
    Nat.card S3 = 6 ∧ ¬ 4 ∣ 6 ∧
    ¬ ∃ L : Subgroup S3,
      (L : Set S3) = ({1, Equiv.swap 0 1} : Set S3) * ({1, Equiv.swap 0 2} : Set S3) := by
  have six : Nat.card S3 = 6 := by
    rw [Nat.card_eq_fintype_card]
    decide
  refine ⟨⟨H, rfl⟩, ⟨K, rfl⟩, card_products, six, by decide, ?_⟩
  rintro ⟨L, hL⟩
  have four : Nat.card L = 4 := by
    rw [← card_products, ← hL]
    rfl
  have lagrange := L.card_subgroup_dvd_card
  rw [four, six] at lagrange
  exact absurd lagrange (by decide)

end Arche.Developments.ProductFormulaAmbiguity.Claim3
