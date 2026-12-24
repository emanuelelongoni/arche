import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Perm

set_option autoImplicit false

namespace Arche.Developments.TorsorFibreOfMultiplication.Check08

/-!
Certificate for the check `dev.grp.actions.torsors.fibre-of-multiplication.check-08`.

In `S₃` let `H = {e, (1 2)}` act on `S₃` by `h • y = y h⁻¹`. The left cosets are `H`,
`(1 3)H = {(1 3), (1 2 3)}` and `(2 3)H = {(2 3), (1 3 2)}`. The transversals
`T = {e, (1 3), (2 3)}` and `T' = {(1 2), (1 2 3), (2 3)}` are the images of the sections
`s` and `s'`. The unique `c` with `s'(b) = c(b) • s(b) = s(b) c(b)⁻¹` takes the values
`(1 2), (1 2), e` on the three cosets, and each wrong option is wrong.

Conventions: points 1, 2, 3 are `0, 1, 2 : Fin 3`; `(1 2) = swap 0 1`, `(1 3) = swap 0 2`,
`(2 3) = swap 1 2`, `(1 2 3) = finRotate 3`, `(1 3 2) = (finRotate 3)⁻¹`; products compose
right to left. The subgroup `H` and the cosets are explicit `Finset`s; the claim `cosets_are_left_cosets`
ties them to "left cosets of `H`" (two elements lie in the same listed coset iff `y⁻¹ y' ∈ H`).
-/

abbrev S3 := Equiv.Perm (Fin 3)

/-- `H = {e, (1 2)}`, as an explicit finset. -/
def H : Finset S3 := {1, Equiv.swap 0 1}

/-- The three left cosets `H`, `(1 3)H`, `(2 3)H`, as explicit finsets. -/
def C0 : Finset S3 := {1, Equiv.swap 0 1}
def C1 : Finset S3 := {Equiv.swap 0 2, finRotate 3}
def C2 : Finset S3 := {Equiv.swap 1 2, (finRotate 3)⁻¹}

/-- The transversals `T` and `T'`. -/
def T : Finset S3 := {1, Equiv.swap 0 2, Equiv.swap 1 2}
def T' : Finset S3 := {Equiv.swap 0 1, finRotate 3, Equiv.swap 1 2}

theorem coset_products :
    Equiv.swap (0 : Fin 3) 2 * Equiv.swap 0 1 = finRotate 3 ∧
    Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 = (finRotate 3)⁻¹ := by
  decide

/-- Every element lies in exactly one of the three cosets. -/
theorem cosets_partition :
    ∀ g : S3, (g ∈ C0 ∨ g ∈ C1 ∨ g ∈ C2) ∧
      ¬ (g ∈ C0 ∧ g ∈ C1) ∧ ¬ (g ∈ C0 ∧ g ∈ C2) ∧ ¬ (g ∈ C1 ∧ g ∈ C2) := by
  decide

/-- The listed sets are the left cosets of `H`: `y` and `y'` are in the same listed coset
iff `y⁻¹ y' ∈ H`. -/
theorem cosets_are_left_cosets :
    ∀ y y' : S3,
      ((y ∈ C0 ∧ y' ∈ C0) ∨ (y ∈ C1 ∧ y' ∈ C1) ∨ (y ∈ C2 ∧ y' ∈ C2)) ↔ y⁻¹ * y' ∈ H := by
  decide

/-- `T` has exactly one element in each coset. -/
theorem T_transversal :
    (T.filter (· ∈ C0)).card = 1 ∧ (T.filter (· ∈ C1)).card = 1 ∧
      (T.filter (· ∈ C2)).card = 1 := by
  decide

/-- `T'` has exactly one element in each coset. -/
theorem T'_transversal :
    (T'.filter (· ∈ C0)).card = 1 ∧ (T'.filter (· ∈ C1)).card = 1 ∧
      (T'.filter (· ∈ C2)).card = 1 := by
  decide

/-- The answer: `s(b) c(b)⁻¹ = s'(b)` with `c = (1 2), (1 2), e`. -/
theorem answer :
    (1 : S3) * (Equiv.swap 0 1)⁻¹ = Equiv.swap 0 1 ∧
    Equiv.swap (0 : Fin 3) 2 * (Equiv.swap 0 1)⁻¹ = finRotate 3 ∧
    Equiv.swap (1 : Fin 3) 2 * (1 : S3)⁻¹ = Equiv.swap 1 2 := by
  decide

/-- In each coset the stated value is the only solution among all `h : S₃`. -/
theorem uniqueness :
    (∀ h : S3, 1 * h⁻¹ = Equiv.swap 0 1 ↔ h = Equiv.swap 0 1) ∧
    (∀ h : S3, Equiv.swap (0 : Fin 3) 2 * h⁻¹ = finRotate 3 ↔ h = Equiv.swap 0 1) ∧
    (∀ h : S3, Equiv.swap (1 : Fin 3) 2 * h⁻¹ = Equiv.swap 1 2 ↔ h = 1) := by
  decide

/-- The three options `e`, `(1 2)`, `(1 3)` are distinct, and `(1 3)` is not in `H`. -/
theorem options_distinct :
    (1 : S3) ≠ Equiv.swap 0 1 ∧ (1 : S3) ≠ Equiv.swap 0 2 ∧
    Equiv.swap (0 : Fin 3) 1 ≠ Equiv.swap 0 2 ∧ Equiv.swap (0 : Fin 3) 2 ∉ H := by
  decide

/-- There are `2 ^ 3 = 8` functions from three cosets to a group of order two. -/
theorem card_functions : Fintype.card (Fin 3 → Fin 2) = 8 := by
  simp

/-- The product `C0 × C1 × C2` of the three cosets has `2 · 2 · 2 = 8` elements. -/
theorem card_product : (C0 ×ˢ C1 ×ˢ C2).card = 8 := by
  decide

/-- The number of left transversals (one element from each coset) is `8`. -/
theorem card_transversals :
    Fintype.card {t : S3 × S3 × S3 // t.1 ∈ C0 ∧ t.2.1 ∈ C1 ∧ t.2.2 ∈ C2} = 8 := by
  rw [Fintype.card_subtype]
  decide

/-- The certificate for check 08. -/
theorem certificate :
    (Equiv.swap (0 : Fin 3) 2 * Equiv.swap 0 1 = finRotate 3 ∧
      Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 = (finRotate 3)⁻¹) ∧
    (∀ g : S3, (g ∈ C0 ∨ g ∈ C1 ∨ g ∈ C2) ∧
      ¬ (g ∈ C0 ∧ g ∈ C1) ∧ ¬ (g ∈ C0 ∧ g ∈ C2) ∧ ¬ (g ∈ C1 ∧ g ∈ C2)) ∧
    (∀ y y' : S3,
      ((y ∈ C0 ∧ y' ∈ C0) ∨ (y ∈ C1 ∧ y' ∈ C1) ∨ (y ∈ C2 ∧ y' ∈ C2)) ↔ y⁻¹ * y' ∈ H) ∧
    ((T.filter (· ∈ C0)).card = 1 ∧ (T.filter (· ∈ C1)).card = 1 ∧
      (T.filter (· ∈ C2)).card = 1) ∧
    ((T'.filter (· ∈ C0)).card = 1 ∧ (T'.filter (· ∈ C1)).card = 1 ∧
      (T'.filter (· ∈ C2)).card = 1) ∧
    ((1 : S3) * (Equiv.swap 0 1)⁻¹ = Equiv.swap 0 1 ∧
      Equiv.swap (0 : Fin 3) 2 * (Equiv.swap 0 1)⁻¹ = finRotate 3 ∧
      Equiv.swap (1 : Fin 3) 2 * (1 : S3)⁻¹ = Equiv.swap 1 2) ∧
    ((∀ h : S3, 1 * h⁻¹ = Equiv.swap 0 1 ↔ h = Equiv.swap 0 1) ∧
      (∀ h : S3, Equiv.swap (0 : Fin 3) 2 * h⁻¹ = finRotate 3 ↔ h = Equiv.swap 0 1) ∧
      (∀ h : S3, Equiv.swap (1 : Fin 3) 2 * h⁻¹ = Equiv.swap 1 2 ↔ h = 1)) ∧
    ((1 : S3) ≠ Equiv.swap 0 1 ∧ (1 : S3) ≠ Equiv.swap 0 2 ∧
      Equiv.swap (0 : Fin 3) 1 ≠ Equiv.swap 0 2 ∧ Equiv.swap (0 : Fin 3) 2 ∉ H) ∧
    Fintype.card (Fin 3 → Fin 2) = 8 ∧
    (C0 ×ˢ C1 ×ˢ C2).card = 8 ∧
    Fintype.card {t : S3 × S3 × S3 // t.1 ∈ C0 ∧ t.2.1 ∈ C1 ∧ t.2.2 ∈ C2} = 8 :=
  ⟨coset_products, cosets_partition, cosets_are_left_cosets, T_transversal, T'_transversal,
    answer, uniqueness, options_distinct, card_functions, card_product, card_transversals⟩

end Arche.Developments.TorsorFibreOfMultiplication.Check08
