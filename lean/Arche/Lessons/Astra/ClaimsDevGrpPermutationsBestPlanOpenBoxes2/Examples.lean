import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevGrpPermutationsBestPlanOpenBoxes2.Examples

/-- The labels are numbered from 1. A move records player, box, and newly visible name. -/
abbrev Move := ℕ × ℕ × ℕ

def labels (n : ℕ) := (List.range n).map Nat.succ

def missing (n : ℕ) (seen : List ℕ) :=
  (labels n).find? (fun p => p ∉ seen) |>.getD 0

def row (moves : List Move) := moves.map (fun e => e.2.2)

inductive Plan where
  | right
  | firstTwo
  | loop

/-- The smallest invisible player stays smallest until their name appears.
For the rightward search, all earlier boxes in the cyclic order remain open.
For the loop search the previous find gives the next box within a turn.
For the fixed list [1,2], exhaustion triggers the smallest-closed fallback. -/
def play (boxes : List ℕ) (plan : Plan) : ℕ → List Move
  | 0 => []
  | k+1 =>
    let past := play boxes plan k
    let p := missing boxes.length (row past)
    let used := past.map (fun e => e.2.1)
    let order := labels boxes.length
    let choices := match plan with
      | .right => order.drop (p-1) ++ order.take (p-1)
      | .firstTwo => [1,2]
      | .loop => match past.getLast? with
        | some (q,_,x) => [if p = q then x else p]
        | none => [p]
    let b := ((choices ++ order).find? (fun i => i ∉ used)).getD 0
    past ++ [(p,b,boxes[b-1]?.getD 0)]

theorem play_one_game :
    play [3,1,4,2] .right 4 = [(1,1,3),(1,2,1),(2,3,4),(2,4,2)] ∧
    row (play [3,1,4,2] .right 4) = [3,1,4,2] := by decide

def closed (boxes : List ℕ) (order : List ℕ) (p : ℕ) :=
  let names := order.map (fun i => boxes[i-1]?.getD 0)
  names.take (names.idxOf p + 1)

theorem and_back :
    play [1,2,3] .firstTwo 3 = [(1,1,1),(2,2,2),(3,3,3)] ∧
    (∀ p ∈ labels 3, p ∈ row (play [1,2,3] .firstTwo 3) ∧
      ((play [1,2,3] .firstTwo 3).map Prod.fst).count p ≤ 2) ∧
    closed [1,2,3] [1,2] 3 = [1,2] ∧ 3 ∉ closed [1,2,3] [1,2] 3 := by decide

/-- Attach the current player's label to each entry in the revealed row. -/
def players (xs : List ℕ) :=
  (List.range xs.length).map fun k => missing xs.length (xs.take k)

def good (xs : List ℕ) : Bool :=
  (labels xs.length).all (fun p => (players xs).count p ≤ 2)

def rows := [[3,1,4,2],[1,4,2,3],[2,3,1,4],[4,1,3,2],[1,3,4,2]]

theorem good_rows :
    rows.map players = [[1,1,2,2],[1,2,2,3],[1,1,1,4],[1,1,2,2],[1,2,2,2]] ∧
    rows.map good = [true,true,false,true,false] := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
theorem fill_the_boxes :
    play [3,4,1,2] .loop 4 = [(1,1,3),(1,3,1),(2,2,4),(2,4,2)] ∧
    ([3,4,1,2] : List ℕ).Perm [1,2,3,4] ∧
    ∀ boxes : List ℕ, boxes.Perm [1,2,3,4] →
      (row (play boxes .loop 4) = [3,1,4,2] ↔ boxes = [3,4,1,2]) := by
  refine ⟨by decide, List.mem_permutations'.mp (by decide), ?_⟩
  have all : ∀ boxes ∈ ([1,2,3,4] : List ℕ).permutations',
      row (play boxes .loop 4) = [3,1,4,2] ↔ boxes = [3,4,1,2] := by decide
  exact fun boxes h => all boxes (List.mem_permutations'.mpr h)

end Arche.Lessons.Astra.ClaimsDevGrpPermutationsBestPlanOpenBoxes2.Examples
