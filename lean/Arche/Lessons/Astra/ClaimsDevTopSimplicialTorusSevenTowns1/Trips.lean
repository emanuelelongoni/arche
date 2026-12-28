import Arche.Lessons.Simplicial.Torus

namespace Arche.Lessons.Astra.ClaimsDevTopSimplicialTorusSevenTowns1.Trips
open Arche.Lessons.Simplicial.Torus

abbrev Town := Fin 7
def fields := Finset.univ.image (Function.uncurry triangle)
def incident (i : Town) (j : Fin 3) := fields.filter (fun T => edge i j ⊆ T)

/- The two entries of a road label encode its start and its step minus one.
Counting the labels, not the images, also certifies unique representation. -/
set_option maxHeartbeats 3000000 in
theorem roads :
    (∀ i j : Town, i ≠ j →
      (Finset.univ.filter (fun u : Town × Fin 3 => edge u.1 u.2 = {i,j})).card = 1) ∧
    (∀ i j, (incident i j).card = 2) ∧
    ∀ i : Town, incident i 2 = {{i,i+1,i+3},{i,i+2,i+3}} ∧
      incident i 0 = {{i,i+1,i+3},{i-2,i,i+1}} ∧
      incident i 1 = {{i,i+2,i+3},{i-1,i,i+2}} := by
  decide +kernel

def triples := (Finset.univ : Finset Town).powersetCard 3
def kind (s : Town) := Finset.univ.image (fun i : Town => ({i,i+s,i+s+s} : Finset Town))

/-- Signed step diary indexed by the residue of the displacement. -/
def diary : Town → ℤ × ℤ := ![(0,0),(1,0),(0,1),(1,1),(-1,-1),(0,-1),(-1,0)]

def trip (i j k : Town) := diary (j-i) + diary (k-j) + diary (i-k)

set_option maxHeartbeats 3000000 in
theorem trips :
    triples.card = 35 ∧ fields.card = 14 ∧ fields ⊆ triples ∧
    (triples \ fields).card = 21 ∧ triples \ fields = kind 1 ∪ kind 2 ∪ kind 3 ∧
    (kind 1).card = 7 ∧ (kind 2).card = 7 ∧ (kind 3).card = 7 ∧
    kind 1 ∩ kind 2 = ∅ ∧ kind 2 ∩ kind 3 = ∅ ∧ kind 1 ∩ kind 3 = ∅ ∧
    ∀ i : Town, trip i (i+1) (i+2) = (2,-1) ∧
      trip i (i+2) (i+4) = (1,3) ∧ trip i (i+3) (i+6) = (3,2) := by
  decide +kernel

end Arche.Lessons.Astra.ClaimsDevTopSimplicialTorusSevenTowns1.Trips
