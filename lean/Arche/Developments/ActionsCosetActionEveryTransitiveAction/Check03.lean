import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Cycle.Concrete
namespace Arche.Developments.ActionsCosetActionEveryTransitiveAction.Check03
open Equiv
set_option maxRecDepth 8000
set_option maxHeartbeats 1000000
abbrev S := Perm (Fin 3)
def t : S := c[0,1]
def u : S := c[0,2]
def v : S := c[1,2]
def r : S := c[0,1,2]
def H : Finset S := {1,t}
def opts : Fin 4 → Finset S := ![H,{1,u},{1,v},{1,r,r⁻¹}]
-- The elements that carry the coset aH, as a set, to itself.
def coset (a : S) : Finset S := H.image (a * ·)
def stab (a : S) : Finset S := Finset.univ.filter fun g => (coset a).image (g * ·) = coset a
theorem certificate : ∀ (i : Fin 3) (j : Fin 4),
    stab (![1,u,v] i) = opts j ↔ j = ![0,2,1] i := by decide

#print axioms certificate
end Arche.Developments.ActionsCosetActionEveryTransitiveAction.Check03
