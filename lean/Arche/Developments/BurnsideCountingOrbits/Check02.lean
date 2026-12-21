import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Defs

set_option autoImplicit false

namespace Arche.Developments.BurnsideCountingOrbits.Check02

/-!
Certificate for the check `dev.grp.actions.burnside.counting-orbits.check-02`.

`G = {e, (1 2), (3 4), (1 2)(3 4)}` acts on the points `1, ..., 5`, modelled as `Fin 5`
(one-based points are zero-based in Lean), inside `Equiv.Perm (Fin 5)`. Here `(1 2)` is
`Equiv.swap 0 1` and `(3 4)` is `Equiv.swap 2 3`. The certificate claims:

* `G4` has four elements and is a subgroup (it contains `1` and is closed under products and
  inverses);
* the rows: the numbers of points fixed by `e`, `(1 2)`, `(3 4)`, `(1 2)(3 4)` are `5, 3, 3, 1`;
* the columns: the numbers of elements of `G4` fixing the points `0, 1, 2, 3, 4` are
  `2, 2, 2, 2, 4` (the check asks for the points `1, 3, 5`, that is `0, 2, 4`);
* both grand totals are `12`.
-/

/-- The group `{e, (1 2), (3 4), (1 2)(3 4)}` as a finite set of permutations of `Fin 5`. -/
def G4 : Finset (Equiv.Perm (Fin 5)) :=
  {1, Equiv.swap 0 1, Equiv.swap 2 3, Equiv.swap 0 1 * Equiv.swap 2 3}

/-- The points of `Fin 5` fixed by `g`. -/
def fix (g : Equiv.Perm (Fin 5)) : Finset (Fin 5) :=
  Finset.univ.filter (fun x : Fin 5 => g x = x)

/-- The elements of `G4` fixing the point `x`. -/
def stab (x : Fin 5) : Finset (Equiv.Perm (Fin 5)) :=
  G4.filter (fun g => g x = x)

theorem card_G4 : G4.card = 4 := by decide

theorem G4_subgroup :
    (1 : Equiv.Perm (Fin 5)) ∈ G4 ∧ (∀ a ∈ G4, ∀ b ∈ G4, a * b ∈ G4) ∧ (∀ a ∈ G4, a⁻¹ ∈ G4) := by
  set_option maxRecDepth 100000 in decide

theorem rows :
    (fix 1).card = 5 ∧ (fix (Equiv.swap 0 1)).card = 3 ∧ (fix (Equiv.swap 2 3)).card = 3 ∧
      (fix (Equiv.swap 0 1 * Equiv.swap 2 3)).card = 1 := by
  decide

theorem columns :
    (stab 0).card = 2 ∧ (stab 1).card = 2 ∧ (stab 2).card = 2 ∧ (stab 3).card = 2 ∧
      (stab 4).card = 4 := by
  decide

theorem totals :
    (∑ g ∈ G4, (fix g).card) = 12 ∧ (∑ x : Fin 5, (stab x).card) = 12 := by
  decide

/-- The grid of fixed points of `G = {e, (1 2), (3 4), (1 2)(3 4)}` on `Fin 5`. -/
theorem certificate :
    (G4.card = 4 ∧
      ((1 : Equiv.Perm (Fin 5)) ∈ G4 ∧ (∀ a ∈ G4, ∀ b ∈ G4, a * b ∈ G4) ∧
        (∀ a ∈ G4, a⁻¹ ∈ G4))) ∧
    ((Finset.univ.filter (fun x : Fin 5 => (1 : Equiv.Perm (Fin 5)) x = x)).card = 5 ∧
      (Finset.univ.filter (fun x : Fin 5 => (Equiv.swap (0 : Fin 5) 1) x = x)).card = 3 ∧
      (Finset.univ.filter (fun x : Fin 5 => (Equiv.swap (2 : Fin 5) 3) x = x)).card = 3 ∧
      (Finset.univ.filter (fun x : Fin 5 =>
        (Equiv.swap (0 : Fin 5) 1 * Equiv.swap (2 : Fin 5) 3) x = x)).card = 1) ∧
    ((G4.filter (fun g => g 0 = 0)).card = 2 ∧ (G4.filter (fun g => g 1 = 1)).card = 2 ∧
      (G4.filter (fun g => g 2 = 2)).card = 2 ∧ (G4.filter (fun g => g 3 = 3)).card = 2 ∧
      (G4.filter (fun g => g 4 = 4)).card = 4) ∧
    ((∑ g ∈ G4, (Finset.univ.filter (fun x : Fin 5 => g x = x)).card) = 12 ∧
      (∑ x : Fin 5, (G4.filter (fun g => g x = x)).card) = 12) :=
  ⟨⟨card_G4, G4_subgroup⟩, rows, columns, totals⟩

end Arche.Developments.BurnsideCountingOrbits.Check02
