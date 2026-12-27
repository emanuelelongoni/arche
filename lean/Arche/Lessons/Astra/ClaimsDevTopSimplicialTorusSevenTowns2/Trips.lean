import Arche.Lessons.Simplicial.Torus

namespace Arche.Lessons.Astra.ClaimsDevTopSimplicialTorusSevenTowns2.Trips
open Arche.Lessons.Simplicial.Torus

def step (i : Fin 7) : ℤ × ℤ :=
  ![(0,0),(1,0),(0,1),(1,1),(-1,-1),(0,-1),(-1,0)] i

def diary (l : List (Fin 7)) : ℤ × ℤ := (l.map step).sum

theorem sumTrip : diary [1-0,4-1,0-4] = (3,2) := by decide

def unitAt (i : Fin 7) : V := fun j => if j = i then 1 else 0

def arc (i j : Fin 7) : Edges :=
  ![0,(unitAt i,0,0),(0,unitAt i,0),(0,0,unitAt i),
    (0,0,-unitAt j),(0,-unitAt j,0),(-unitAt j,0)] (j-i)

def walk : List (Fin 7) → Edges
  | i :: j :: xs => arc i j + walk (j :: xs)
  | _ => 0

def bounds (l : List (Fin 7)) := ∃ t, faces t = walk l

lemma test (l : List (Fin 7)) :
    bounds l ↔ (∀ i, X (walk l) i = 0) ∧ total (U (walk l)) = 0 := by
  unfold bounds
  rw [← eliminate]
  change (X (walk l), total (U (walk l))) = (0,0) ↔ _
  rw [Prod.mk.injEq, funext_iff]
  rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
theorem whichBounds :
    ¬ bounds [0,1,2,3,0] ∧ ¬ bounds [0,2,4,6,0] ∧
    bounds [0,1,3,2,0] ∧ ¬ bounds [0,3,6,0] ∧
    diary [1,1,1,-3] = (2,-1) ∧ diary [2,2,2,1] = (1,3) ∧
    diary [1,2,-1,-2] = (0,0) ∧ diary [3,3,1] = (3,2) := by
  simp only [test, sum7]
  decide

end Arche.Lessons.Astra.ClaimsDevTopSimplicialTorusSevenTowns2.Trips
