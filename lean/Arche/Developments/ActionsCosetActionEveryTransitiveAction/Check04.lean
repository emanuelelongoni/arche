import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Cycle.Concrete
namespace Arche.Developments.ActionsCosetActionEveryTransitiveAction.Check04
open Equiv
set_option maxRecDepth 8000
set_option maxHeartbeats 1000000
abbrev S := Perm (Fin 3)
def t : S := c[0,1]
def u : S := c[0,2]
def v : S := c[1,2]
def r : S := c[0,1,2]
def H : Finset S := {1,t}
theorem certificate :
    (∀ h g : S, (h*g) 0 = h (g 0)) ∧
    (¬ ∀ (h : S) i, r (h i) = h (r i)) ∧
    (¬ ∀ (h : S) (i : Fin 3), (fun _ : Fin 3 => (0 : Fin 3)) (h i) = h 0) ∧
    (∀ h g : S, h*g*t = h*(g*t)) ∧
    (¬ ∀ h g : S, (h*g)⁻¹ = h*g⁻¹) :=
  ⟨fun _ _ => rfl, fun e => (by decide : r (t 0) ≠ t (r 0)) (e t 0),
    fun e => (by decide : (0 : Fin 3) ≠ t 0) (e t 0), fun _ _ => mul_assoc ..,
    fun e => (by decide : (r*1)⁻¹ ≠ r*(1:S)⁻¹) (e r 1)⟩

#print axioms certificate
end Arche.Developments.ActionsCosetActionEveryTransitiveAction.Check04
