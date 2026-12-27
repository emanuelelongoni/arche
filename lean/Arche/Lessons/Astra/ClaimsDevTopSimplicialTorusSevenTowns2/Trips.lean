import Arche.Lessons.Simplicial.Torus

namespace Arche.Lessons.Astra.ClaimsDevTopSimplicialTorusSevenTowns2.Trips
open Arche.Lessons.Simplicial.Torus

def step (i : Fin 7) : ℤ × ℤ :=
  ![(0,0),(1,0),(0,1),(1,1),(-1,-1),(0,-1),(-1,0)] i

def diary (l : List (Fin 7)) : ℤ × ℤ := (l.map step).sum

theorem sumTrip : diary [1-0,4-1,0-4] = (3,2) := by decide

end Arche.Lessons.Astra.ClaimsDevTopSimplicialTorusSevenTowns2.Trips
