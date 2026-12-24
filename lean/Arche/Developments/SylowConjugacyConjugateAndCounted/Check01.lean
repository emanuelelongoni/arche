import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Cycle.Concrete

namespace Arche.Developments.SylowConjugacyConjugateAndCounted.Check01

open Equiv
set_option maxHeartbeats 4000000
abbrev G := Perm (Fin 4)
def a : G := swap 0 1
def b : G := swap 1 2
def c : G := swap 2 3
def r : G := c[0,1,2,3]
def x : G := a*c
def y : G := swap 0 2 * swap 1 3
def z : G := swap 0 3 * b
def square : List G := [1,r,y,r⁻¹,swap 0 2, swap 1 3,x,z]
def count (H : List G) : ℕ :=
  ([1,a,b].filter fun g => H.all fun h => square.contains (g⁻¹*h*g)).length

def coset (g : G) := square.map (g * ·)
def conjugate (g : G) := (square.map fun h => g*h*g⁻¹).toFinset

theorem certificate :
    (square.all fun h => square.contains h⁻¹ && square.all fun k => square.contains (h*k)) = true ∧
    ([1,a,b].flatMap coset).Nodup ∧ ([1,a,b].flatMap coset).length = 24 ∧
    conjugate a = [1,c[0,1,3,2],z,c[0,2,3,1],swap 0 3,b,x,y].toFinset ∧
    conjugate b = [1,c[0,2,1,3],x,c[0,3,1,2],a,c,y,z].toFinset ∧
    count [1,a] = 1 ∧ count [1,r,y,r⁻¹] = 1 ∧ count [1,x] = 3 ∧
    count [1,a,c,x] = 1 ∧ count [1,x,y,z] = 3 := by decide
#print axioms certificate
end Arche.Developments.SylowConjugacyConjugateAndCounted.Check01
