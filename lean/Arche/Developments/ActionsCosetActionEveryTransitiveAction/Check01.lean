import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Cycle.Concrete
namespace Arche.Developments.ActionsCosetActionEveryTransitiveAction.Check01
open Equiv
set_option maxRecDepth 8000
set_option maxHeartbeats 1000000
abbrev S := Perm (Fin 3)
def t : S := c[0,1]
def u : S := c[0,2]
def v : S := c[1,2]
def r : S := c[0,1,2]
def H : Finset S := {1,t}
def rows : Fin 3 → Finset S := ![H,{u,r},{v,r⁻¹}]
theorem certificate : ∀ i j : Fin 3,
    (rows i).image (r * ·) = rows j ↔ j = ![1,2,0] i := by decide

#print axioms certificate
end Arche.Developments.ActionsCosetActionEveryTransitiveAction.Check01
