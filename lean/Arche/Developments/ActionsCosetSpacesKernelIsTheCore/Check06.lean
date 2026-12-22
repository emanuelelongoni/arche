import Mathlib.GroupTheory.Perm.Cycle.Concrete

namespace Arche.Developments.ActionsCosetSpacesKernelIsTheCore.Check06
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

-- Compare the permutations by their values on every representative.
def count (G H : List (P n)) :=
  (G.map fun g => G.map fun a => coset H (g*a)).toFinset.card
theorem certificate :
    count S [1,t] = 6 ∧ count D [1,s] = 8 ∧ count D [1,r^2] = 4 ∧
    count D [1,r,r^2,r^3] = 2 := by decide
#print axioms certificate
end Arche.Developments.ActionsCosetSpacesKernelIsTheCore.Check06
