import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Cycle.Concrete
namespace Arche.Developments.ActionsCosetActionEveryTransitiveAction.Check10
open Equiv
set_option maxRecDepth 8000
set_option maxHeartbeats 1000000
abbrev S := Perm (Fin 3)
def t : S := c[0,1]
def u : S := c[0,2]
def v : S := c[1,2]
def r : S := c[0,1,2]
def H : Finset S := {1,t}
def opts : Fin 3 → Finset S := ![H,{1,u},{1,v}]
-- The elements that carry the coset aH, or Ha under right multiplication by the inverse, to itself.
def left (a : S) : Finset S := H.image (a * ·)
def right (a : S) : Finset S := H.image (· * a)
def stabLeft (a : S) : Finset S := Finset.univ.filter fun g => (left a).image (g * ·) = left a
def stabRight (a : S) : Finset S :=
  Finset.univ.filter fun g => (right a).image (· * g⁻¹) = right a
theorem certificate : ∀ j : Fin 3, (stabLeft r = opts j ↔ j = 2) ∧
    (stabRight r = opts j ↔ j = 1) := by decide

#print axioms certificate
end Arche.Developments.ActionsCosetActionEveryTransitiveAction.Check10
