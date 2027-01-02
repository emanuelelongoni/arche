import Arche.Lessons.Astra.CombCorridorsHardQuestions4.Counts

namespace Arche.Lessons.Astra.CombCorridorsHardQuestions4.Walk

open Census
open Counts

def crossings : ℕ → ℕ → Path × Path × Path
  | 0, j =>
    let k := 6 * j + 3
    ([k], [k], [k])
  | n + 1, j =>
    let a := 6 * j + 3
    let b := a + 1
    let c := a + 2
    let d := a + 3
    let e := a + 4
    let f := a + 5
    let (ab, ac, bc) := crossings n (j + 1)
    ([a, d, c, f] ++ bc.reverse ++ [e, b],
      [a, b, e, f] ++ ac.reverse ++ [d, c],
      [b, a, d] ++ ab ++ [e, f, c])

def start (n : ℕ) : Path := 0 :: ((crossings n 0).1 ++ [1, 2])
def finish (n : ℕ) : Path := 0 :: ((crossings n 0).2.1 ++ [2, 1])

def closes (n : ℕ) (p : Path) : Bool :=
  p.head? == some 0 && p[1]? == some 3 && p.length == order n &&
  decide p.Nodup && p.all (fun v => decide (v < order n)) &&
  (closingEdges p).all fun (v, w) => (atVertex (table n) v).contains w

/-- The state stores the room in reverse order and the pivot of its return door. -/
abbrev State := Path × Option ℕ

inductive Turn where
  | stop
  | next (newState : State)
  | invalid
  deriving DecidableEq

def turn (t : Adjacency) : State → Turn
  | (last :: prior :: rest, back) =>
    let room := last :: prior :: rest
    let forward := (atVertex t last).filter fun v => v != 0 && v != prior && some v != back
    match forward with
    | [] => .stop
    | [pivot] =>
      match room.idxOf? pivot with
      | some cut => .next ((room.take cut).reverse ++ room.drop cut, some pivot)
      | none => .invalid
    | _ => .invalid
  | _ => .invalid

/-- Counts steps only up to the first room with no forward door. -/
def follow (t : Adjacency) : ℕ → State → Option (ℕ × Path)
  | 0, _ => none
  | fuel + 1, state =>
    match turn t state with
    | .stop => some (0, state.1.reverse)
    | .next next => (follow t fuel next).map fun (steps, path) => (steps + 1, path)
    | .invalid => none

def walkLength : Fin 5 → ℕ := ![1, 10, 34, 99, 275]

private theorem walk_at (n : Fin 5) :
    closes n.val (start n.val) = true ∧ closes n.val (finish n.val) = true ∧
    edgeKey (roads n.val) (start n.val) ≠ edgeKey (roads n.val) (finish n.val) ∧
    follow (table n.val) (walkLength n + 1) ((start n.val).reverse, none) =
      some (walkLength n, finish n.val) ∧
    follow (table n.val) (walkLength n + 1) ((finish n.val).reverse, none) =
      some (walkLength n, start n.val) := by
  set_option maxRecDepth 8192 in
  set_option maxHeartbeats 0 in
  fin_cases n <;> decide +kernel

def roomsFour : List Path :=
  (suffixes (table 0) none 2 3 6).map (fun p => 0 :: 3 :: p)

def cyclesThroughFour (v : ℕ) : List Roads :=
  (cycleEdges 0).filter fun r => r.contains (0, v) || r.contains (v, 0)

theorem example_four :
    (∀ x y : Fin 4, x ≠ y → Adj (roads 0) x.val y.val) ∧
    (cycleEdges 0).toFinset = ([start 0, finish 0, [0, 1, 3, 2]].map (edgeKey (roads 0))).toFinset ∧
    (∀ v : Fin 4, v ≠ 0 → (cyclesThroughFour v.val).length = 2) ∧
    roomsFour = [start 0, finish 0] ∧
    turn (table 0) ((start 0).reverse, none) =
      Turn.next ((finish 0).reverse, some 3) := by
  unfold Adj
  decide +kernel

theorem example_ten :
    roads 1 = [(0, 1), (0, 2), (1, 2), (0, 3), (1, 4), (2, 5),
      (3, 4), (3, 6), (4, 7), (5, 6), (5, 8), (7, 8), (6, 9), (7, 9), (8, 9)] ∧
    start 1 = [0, 3, 6, 5, 8, 9, 7, 4, 1, 2] ∧
    finish 1 = [0, 3, 4, 7, 8, 9, 6, 5, 2, 1] ∧
    follow (table 1) 11 ((start 1).reverse, none) = some (10, finish 1) := by
  decide +kernel

theorem certificate :
    (∀ x y : Fin 4, x ≠ y → Adj (roads 0) x.val y.val) ∧
    (cycleEdges 0).toFinset = ([start 0, finish 0, [0, 1, 3, 2]].map (edgeKey (roads 0))).toFinset ∧
    (∀ v : Fin 4, v ≠ 0 → (cyclesThroughFour v.val).length = 2) ∧
    roomsFour = [start 0, finish 0] ∧
    turn (table 0) ((start 0).reverse, none) =
      Turn.next ((finish 0).reverse, some 3) ∧
    roads 1 = [(0, 1), (0, 2), (1, 2), (0, 3), (1, 4), (2, 5),
      (3, 4), (3, 6), (4, 7), (5, 6), (5, 8), (7, 8), (6, 9), (7, 9), (8, 9)] ∧
    start 1 = [0, 3, 6, 5, 8, 9, 7, 4, 1, 2] ∧
    finish 1 = [0, 3, 4, 7, 8, 9, 6, 5, 2, 1] ∧
    follow (table 1) 11 ((start 1).reverse, none) = some (10, finish 1) ∧
    (∀ n : Fin 5, order n.val = (![4, 10, 16, 22, 28] : Fin 5 → ℕ) n ∧
      (cycleEdges n.val).length = 3 ∧
      closes n.val (start n.val) = true ∧ closes n.val (finish n.val) = true ∧
      edgeKey (roads n.val) (start n.val) ≠ edgeKey (roads n.val) (finish n.val) ∧
      follow (table n.val) (walkLength n + 1) ((start n.val).reverse, none) =
        some (walkLength n, finish n.val) ∧
      follow (table n.val) (walkLength n + 1) ((finish n.val).reverse, none) =
        some (walkLength n, start n.val)) := by
  obtain ⟨hgraph, hcycles, htwo, hrooms, hturn⟩ := example_four
  obtain ⟨hroads, hstart, hfinish, hwalk⟩ := example_ten
  exact ⟨hgraph, hcycles, htwo, hrooms, hturn, hroads, hstart, hfinish, hwalk,
    fun n => ⟨(by fin_cases n <;> decide), counts n, walk_at n⟩⟩

end Arche.Lessons.Astra.CombCorridorsHardQuestions4.Walk
