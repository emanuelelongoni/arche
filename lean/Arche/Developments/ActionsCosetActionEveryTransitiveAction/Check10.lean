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
def stab (a : S) : Finset S := Finset.univ.filter fun g => a⁻¹ * g * a ∈ H
theorem certificate : ∀ j : Fin 3, (stab r = opts j ↔ j = 2) ∧
    (Finset.univ.filter (fun g : S => r * g⁻¹ * r⁻¹ ∈ H) = opts j ↔ j = 1) := by decide

#print axioms certificate
end Arche.Developments.ActionsCosetActionEveryTransitiveAction.Check10
