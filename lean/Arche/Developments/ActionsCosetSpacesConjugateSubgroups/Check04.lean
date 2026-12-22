import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.SpecificGroups.Alternating

namespace Arche.Developments.ActionsCosetSpacesConjugateSubgroups.Check04
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
abbrev P := Equiv.Perm (Fin 3)
def t : P := Equiv.swap 0 1
def u : P := Equiv.swap 1 2
def v : P := Equiv.swap 0 2
def a : P := v * u

-- Cosets of the stabilisers are labelled by images of 2 and 0.
def descends (f : P → P) := ∀ g h : P, g 2 = h 2 → f g 0 = f h 0

theorem certificate :
    (∀ g : P, (g 2 = 2 ↔ g = 1 ∨ g = t) ∧ (g 0 = 0 ↔ g = 1 ∨ g = u)) ∧
    a⁻¹ * t * a = u ∧ ¬ descends id ∧ ¬ descends (a * ·) ∧
    descends (· * a) ∧ ¬ descends (· * a⁻¹) := by
  unfold descends
  decide
#print axioms certificate

end Arche.Developments.ActionsCosetSpacesConjugateSubgroups.Check04
