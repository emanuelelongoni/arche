import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.SpecificGroups.Alternating

namespace Arche.Developments.ProductsDirectNormalComplement.Check02

abbrev S := Equiv.Perm (Fin 3)
abbrev t : S := Equiv.swap 0 1
abbrev c : S := finRotate 3
def H : Finset S := {1, t}
def A : Finset S := {1, c, c⁻¹}

theorem certificate :
    t*c*t⁻¹ = c⁻¹ ∧ t*c*t⁻¹*c⁻¹ = c ∧ c ∈ A ∧ c ∉ H ∧
    c ≠ 1 ∧ c ≠ c⁻¹ ∧ c ≠ t ∧
    (Equiv.swap 0 2 : S)*t*(Equiv.swap 0 2)⁻¹ = Equiv.swap 1 2 ∧
    Equiv.swap 1 2 ∉ H := by decide

#print axioms certificate
end Arche.Developments.ProductsDirectNormalComplement.Check02
