import Mathlib.GroupTheory.Perm.Cycle.Concrete

namespace Arche.Developments.ActionsCosetSpacesKernelIsTheCore.Check07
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

-- Core membership means fixing every translate of x.
def gap (G : List (P n)) :=
  let X := List.finRange n
  X.any fun x => G.any fun g =>
    (G.all fun a => decide (g (a x) = a x)) && X.any fun y => decide (g y ≠ y)
def extended : List (P 4) := [1,c[0,1],c[0,2],c[1,2],c[0,1,2],c[0,2,1]]
-- For the trivial action list both group elements by their images.
theorem certificate :
    gap S = false ∧ gap extended = true ∧ gap D = false ∧
    gap ([1,t] : List (P 3)) = true ∧ gap ([1,1] : List (P 2)) = false := by decide
#print axioms certificate
end Arche.Developments.ActionsCosetSpacesKernelIsTheCore.Check07
