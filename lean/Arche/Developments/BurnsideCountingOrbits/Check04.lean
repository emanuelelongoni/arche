import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Data.Multiset.Basic

set_option autoImplicit false

namespace Arche.Developments.BurnsideCountingOrbits.Check04

/-!
Certificate for the check `dev.grp.actions.burnside.counting-orbits.check-04`.

The four rotations of a square, indexed by `k : Fin 4` (the number of quarter turns), act on the
`16` colourings `c : Fin 4 → Bool` of its corners in black and white: the colour at corner `i`
moves to corner `i + k`, so `(rot k c) i = c (i - k)`. The certificate states:

1. `rot` is an action of the cyclic group of order `4`: `rot 0 c = c` and
   `rot (j + k) c = rot j (rot k c)`.
2. There are `16` colourings.
3. The numbers of colourings fixed by the rotations through `0°, 90°, 180°, 270°` are
   `16, 2, 4, 2`.
4. The number of orbits, counted directly as the number of distinct sets `{rot k c | k}`, is `6`.
5. The sum over `k` of the number of colourings fixed by `rot k` equals `4` times the number of
   orbits.
6. The sizes of the six orbits form the multiset `{1, 1, 2, 4, 4, 4}`.
-/

/-- The rotation through `k` quarter turns: the colour at corner `i` moves to corner `i + k`. -/
def rot (k : Fin 4) (c : Fin 4 → Bool) : Fin 4 → Bool := fun i => c (i - k)

/-- The set of colourings fixed by the rotation through `k` quarter turns. -/
def fixedBy (k : Fin 4) : Finset (Fin 4 → Bool) :=
  Finset.univ.filter (fun c => rot k c = c)

/-- The orbit of a colouring under the four rotations, as a finite set of colourings. -/
def orbit (c : Fin 4 → Bool) : Finset (Fin 4 → Bool) :=
  Finset.univ.image (fun k => rot k c)

/-- The set of all orbits. -/
def orbits : Finset (Finset (Fin 4 → Bool)) :=
  Finset.univ.image orbit

theorem rot_zero (c : Fin 4 → Bool) : rot 0 c = c := by
  funext i
  simp [rot]

theorem rot_add (j k : Fin 4) (c : Fin 4 → Bool) : rot (j + k) c = rot j (rot k c) := by
  funext i
  simp only [rot]
  rw [sub_add_eq_sub_sub]

theorem card_colourings : Fintype.card (Fin 4 → Bool) = 16 := by
  decide

theorem fixed_counts :
    (fixedBy 0).card = 16 ∧ (fixedBy 1).card = 2 ∧ (fixedBy 2).card = 4 ∧
      (fixedBy 3).card = 2 := by
  decide

theorem orbits_card : orbits.card = 6 := by
  decide

theorem average : ∑ k : Fin 4, (fixedBy k).card = 4 * orbits.card := by
  decide

theorem orbit_sizes : orbits.val.map Finset.card = {1, 1, 2, 4, 4, 4} := by
  decide

/-- All claims of the check. -/
theorem certificate :
    (∀ c : Fin 4 → Bool, rot 0 c = c) ∧
    (∀ (j k : Fin 4) (c : Fin 4 → Bool), rot (j + k) c = rot j (rot k c)) ∧
    Fintype.card (Fin 4 → Bool) = 16 ∧
    ((Finset.univ.filter (fun c : Fin 4 → Bool => rot 0 c = c)).card = 16 ∧
      (Finset.univ.filter (fun c : Fin 4 → Bool => rot 1 c = c)).card = 2 ∧
      (Finset.univ.filter (fun c : Fin 4 → Bool => rot 2 c = c)).card = 4 ∧
      (Finset.univ.filter (fun c : Fin 4 → Bool => rot 3 c = c)).card = 2) ∧
    (Finset.univ.image (fun c : Fin 4 → Bool =>
        (Finset.univ.image (fun k : Fin 4 => rot k c)))).card = 6 ∧
    (∑ k : Fin 4, (Finset.univ.filter (fun c : Fin 4 → Bool => rot k c = c)).card =
      4 * (Finset.univ.image (fun c : Fin 4 → Bool =>
        (Finset.univ.image (fun k : Fin 4 => rot k c)))).card) ∧
    ((Finset.univ.image (fun c : Fin 4 → Bool =>
        (Finset.univ.image (fun k : Fin 4 => rot k c)))).val.map Finset.card =
      ({1, 1, 2, 4, 4, 4} : Multiset ℕ)) :=
  ⟨rot_zero, rot_add, card_colourings, fixed_counts, orbits_card, average, orbit_sizes⟩

end Arche.Developments.BurnsideCountingOrbits.Check04
