import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.SpecificGroups.Alternating

namespace Arche.Developments.ProductsDirectNormalComplement.Check09

abbrev S := Equiv.Perm (Fin 3)
abbrev t : S := Equiv.swap 0 1
abbrev c : S := finRotate 3
def H : Finset S := {1, t}
def A : Finset S := {1, c, c⁻¹}

def inside (n h : S) := n = h⁻¹

theorem certificate :
    inside 1 1 ∧ inside t t ∧ ¬inside c c ∧ inside c⁻¹ c ∧
    ¬inside 1 t ∧ inside c c⁻¹ ∧
    ∀ h : S, (h⁻¹*h, h) = (1, h) := by
  unfold inside
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun h => by simp⟩ <;> decide

#print axioms certificate
end Arche.Developments.ProductsDirectNormalComplement.Check09
