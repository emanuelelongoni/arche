import Mathlib.GroupTheory.Perm.Cycle.Concrete

namespace Arche.Developments.ActionsCosetSpacesKernelIsTheCore.Check01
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
def space (G H : List (P n)) := (G.map (coset H)).toFinset
def kerList (G H : List (P n)) :=
  G.filter fun g => G.all fun a => decide (coset H (g*a) = coset H a)

def fixed (g : P 3) :=
  (([1,u,v].filter fun a => decide (coset [1,t] (g*a) = coset [1,t] a)) : List (P 3)).length

theorem certificate :
    (space S [1,t]).card = 3 ∧ space S [1,t] = space [1,u,v] [1,t] ∧
    fixed 1 = 3 ∧ fixed t = 1 ∧ fixed u = 1 ∧ fixed z = 0 ∧
    (kerList S [1,t]).length = 1 := by decide
#print axioms certificate
end Arche.Developments.ActionsCosetSpacesKernelIsTheCore.Check01
