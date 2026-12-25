import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Card

set_option autoImplicit false

namespace Arche.Developments.AllLampsOn.Claim4

/-!
Certificate for the claim `m4` of `dev.lin.dual.transpose.all-lamps-on`: the small arrangements.
The lamps in a row are `0, 1, ..., n - 1`, and the nine lamps in a square are the pairs
`(row, column)` of numbers 0, 1, 2.
-/

/-- Press the button of the lamp `j`: it switches the lamp `j` and all neighbours of `j`. Here
`N j i` says that `i` is a neighbour of `j`, and `true` means "on". -/
def press {ι : Type*} [DecidableEq ι] (N : ι → ι → Prop) [DecidableRel N]
    (s : ι → Bool) (j : ι) : ι → Bool :=
  fun i => if i = j ∨ N j i then !s i else s i

/-- The state after pressing the buttons of a list one after the other, from "all lamps off". -/
def after {ι : Type*} [DecidableEq ι] (N : ι → ι → Prop) [DecidableRel N] (l : List ι) :
    ι → Bool :=
  l.foldl (press N) fun _ => false

/-- Neighbours in a row: the numbers differ by one. -/
abbrev Next {n : ℕ} (i j : Fin n) : Prop := i.val + 1 = j.val ∨ j.val + 1 = i.val

/-- Neighbours in the square: next to each other in a row or in a column. -/
abbrev NextInSquare (p q : Fin 3 × Fin 3) : Prop :=
  (p.1 = q.1 ∧ Next p.2 q.2) ∨ (p.2 = q.2 ∧ Next p.1 q.1)

/-- The four corners and the middle. -/
def cornersAndMiddle : List (Fin 3 × Fin 3) := [(0, 0), (0, 2), (2, 0), (2, 2), (1, 1)]

/-- The claim `m4`. -/
theorem certificate :
    -- three in a row: the middle button
    (∀ i, after (Next (n := 3)) [1] i = true) ∧
    -- four in a row: the first and the last
    (∀ i, after (Next (n := 4)) [0, 3] i = true) ∧
    -- the square: the four corners and the middle
    (∀ i, after NextInSquare cornersAndMiddle i = true) ∧
    -- each lamp is switched by exactly one or exactly three of these five buttons
    (∀ i, (cornersAndMiddle.filter fun j => i = j ∨ NextInSquare j i).length = 1 ∨
      (cornersAndMiddle.filter fun j => i = j ∨ NextInSquare j i).length = 3) ∧
    -- the middle button switches five lamps
    (Finset.univ.filter fun i : Fin 3 × Fin 3 =>
      i = (1, 1) ∨ NextInSquare (1, 1) i).card = 5 := by
  decide

end Arche.Developments.AllLampsOn.Claim4
