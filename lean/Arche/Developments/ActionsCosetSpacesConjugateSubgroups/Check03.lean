import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.SpecificGroups.Alternating

namespace Arche.Developments.ActionsCosetSpacesConjugateSubgroups.Check03
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
abbrev P := Equiv.Perm (Fin 3)
def t : P := Equiv.swap 0 1
def u : P := Equiv.swap 1 2
def v : P := Equiv.swap 0 2
def a : P := v * u

-- Each subgroup has just one nonidentity element.
def carries (b : P) := b⁻¹ * t * b = u

theorem certificate :
    t * t = 1 ∧ u * u = 1 ∧
    (∀ b : P, ({1, t} : Finset P).image (fun x => b⁻¹ * x * b) = {1, u} ↔ b = v ∨ b = a) ∧
    (∀ b : P, carries b ↔ b = v ∨ b = a) ∧
    ¬ carries 1 ∧ ¬ carries t ∧ carries v ∧ ¬ carries u ∧
    ¬ carries (t * u) ∧ carries a ∧ a = v * u ∧
    (∀ b : P, b⁻¹ * t * b = 1 ↔ False) := by
  unfold carries
  decide
#print axioms certificate

end Arche.Developments.ActionsCosetSpacesConjugateSubgroups.Check03
