import Mathlib.GroupTheory.Perm.Cycle.Concrete

namespace Arche.Developments.ActionsCosetSpacesKernelIsTheCore.Check04
open Equiv
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

abbrev P (n : ℕ) := Perm (Fin n)
def t : P 3 := c[0,1]
def u : P 3 := c[0,2]
def v : P 3 := c[1,2]
def z : P 3 := c[0,1,2]
def S : List (P 3) := [1,t,u,v,z,z⁻¹]
def r : P 4 := c[0,1,2,3]
def s : P 4 := c[1,3]
def D : List (P 4) := [1,r,r^2,r^3,s,r*s,r^2*s,r^3*s]
variable {n : ℕ}
def coset (H : List (P n)) (a : P n) := (H.map (a * ·)).toFinset

def ok (H : List (P 4)) :=
  H.all fun h => D.all fun a => decide (coset H (h*a) = coset H a)
theorem certificate :
    ok [1,s] = false ∧ ok [1,r^2] = true ∧ ok [1,r,r^2,r^3] = true ∧
    ok [1,r*s] = false ∧ ok [1] = true ∧ ok D = true := by decide
#print axioms certificate
end Arche.Developments.ActionsCosetSpacesKernelIsTheCore.Check04
