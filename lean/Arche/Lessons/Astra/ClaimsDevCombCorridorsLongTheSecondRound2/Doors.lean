import Mathlib

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevCombCorridorsLongTheSecondRound2.Doors

def path : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8]

/-- At the last town only the reported neighbours other than the first town
and the immediate predecessor can be pivots. -/
def pivots : List ℕ :=
  ([3, 5, 7] : List ℕ).filter (fun x => x != path.headD 0 && x != path.dropLast.getLastD 0)

def bend (atTown : ℕ) : List ℕ :=
  let cut := path.idxOf atTown + 1
  path.take cut ++ (path.drop cut).reverse

theorem newEnd :
    pivots = [3, 5] ∧
    bend 3 = [1, 2, 3, 8, 7, 6, 5, 4] ∧ (bend 3).getLast? = some 4 ∧
    bend 5 = [1, 2, 3, 4, 5, 8, 7, 6] ∧ (bend 5).getLast? = some 6 := by
  decide +kernel

/-- A flagged old door is a passage into the piece from the stated side.
Other doors keep their cost of one, and there are no stays at the replaced town. -/
def cost (flag : Bool) : ℕ := if flag then 10 else 1

private theorem cost_sum (doors : List Bool) :
    (doors.map cost).sum = doors.length + 9 * doors.count true := by
  induction doors with
  | nil => simp
  | cons flag rest ih =>
    cases flag <;> simp [cost, ih, List.sum_cons] <;> omega

theorem twelveDoors (doors : List Bool) (oldCount : doors.length = 12)
    (passes : doors.count true = 3) :
    doors.count false = 9 ∧ (doors.map cost).sum = 39 := by
  have split (xs : List Bool) : xs.count false + xs.count true = xs.length := by
    induction xs with
    | nil => simp
    | cons flag rest ih =>
      cases flag <;> simp <;> omega
  rw [cost_sum, oldCount, passes]
  have totals := split doors
  omega

end Arche.Lessons.Astra.ClaimsDevCombCorridorsLongTheSecondRound2.Doors
