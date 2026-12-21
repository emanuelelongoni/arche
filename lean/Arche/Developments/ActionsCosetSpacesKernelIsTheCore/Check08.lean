import Mathlib.GroupTheory.Perm.Cycle.Concrete

namespace Arche.Developments.ActionsCosetSpacesKernelIsTheCore.Check08
open Equiv
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

abbrev P (n : ℕ) := Perm (Fin n)
def r : P 4 := c[0,1,2,3]
def s : P 4 := c[1,3]
def D : List (P 4) := [1,r,r^2,r^3,s,r*s,r^2*s,r^3*s]
variable {n : ℕ}

def a : P 6 := c[0,1,2,3,4,5]
def b : P 6 := c[1,5] * c[2,4]
def hex : List (P 6) := [1,a,a^2,a^3,a^4,a^5,b,a*b,a^2*b,a^3*b,a^4*b,a^5*b]
def row (G : List (P n)) (X : List (Finset (Fin n))) (x : Finset (Fin n)) :=
  let fixes := fun (g : P n) (y : Finset (Fin n)) => decide (y.image g = y)
  ((G.filter fun g => fixes g x).length, (G.filter fun g => X.all (fixes g)).length)
theorem certificate :
    row D [{0,2},{1,3}] {0,2} = (4,4) ∧
    row D [{0},{1},{2},{3}] {0} = (2,1) ∧
    row hex [{0,3},{1,4},{2,5}] {0,3} = (4,2) := by decide
#print axioms certificate
end Arche.Developments.ActionsCosetSpacesKernelIsTheCore.Check08
