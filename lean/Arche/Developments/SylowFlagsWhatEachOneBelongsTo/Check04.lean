import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.Finset.Powerset

namespace Arche.Developments.SylowFlagsWhatEachOneBelongsTo.Check04

open Equiv

/-- The four elements `e`, `(1 2)`, `(3 4)`, `(1 2)(3 4)` of `H`; the labels are `0, 1, 2, 3`. -/
def H : Finset (Perm (Fin 4)) := {1, swap 0 1, swap 2 3, swap 0 1 * swap 2 3}

/-- A splitting of the labels into two pairs is a set `{a, aᶜ}` with `a` of two elements. -/
def splittings : Finset (Finset (Finset (Fin 4))) :=
  (Finset.univ.filter fun a : Finset (Fin 4) => a.card = 2).image fun a => {a, aᶜ}

/-- `σ` carries the pairs of the splitting `s` to pairs of `s`. -/
abbrev Keeps (σ : Perm (Fin 4)) (s : Finset (Finset (Fin 4))) : Prop :=
  s.image (fun a => a.image σ) = s

/-- `H` has four elements and is closed under products and inverses. The splittings are `12 | 34`,
`13 | 24` and `14 | 23`, three in number, and `4`, `2` and `2` elements of `H` keep them. -/
theorem certificate :
    (H.card = 4 ∧ 1 ∈ H ∧ (∀ a ∈ H, a⁻¹ ∈ H) ∧ ∀ a ∈ H, ∀ b ∈ H, a * b ∈ H) ∧
    (splittings.card = 3 ∧
      splittings = {{{0, 1}, {2, 3}}, {{0, 2}, {1, 3}}, {{0, 3}, {1, 2}}}) ∧
    (H.filter fun σ => Keeps σ {{0, 1}, {2, 3}}).card = 4 ∧
    (H.filter fun σ => Keeps σ {{0, 2}, {1, 3}}).card = 2 ∧
    (H.filter fun σ => Keeps σ {{0, 3}, {1, 2}}).card = 2 := by
  decide +kernel

end Arche.Developments.SylowFlagsWhatEachOneBelongsTo.Check04
