import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.SpecificGroups.Alternating

namespace Arche.Developments.ProductsDirectNormalComplement.Check03

abbrev S := Equiv.Perm (Fin 3)
abbrev t : S := Equiv.swap 0 1
abbrev c : S := finRotate 3
def H : Finset S := {1, t}
def A : Finset S := {1, c, c⁻¹}

def ρ (g : S) := if g ∈ A then g else g*t

set_option maxHeartbeats 1000000 in
theorem certificate :
    (∀ g : S, ∃ n ∈ A, ∃ h ∈ H, n*h = g) ∧
    (∀ n ∈ A, ∀ h ∈ H, ρ (n*h) = n) ∧
    t*c*t⁻¹ = c⁻¹ ∧ ρ t = 1 ∧ ρ c = c ∧ ρ (t*c) = c⁻¹ ∧
    [(1 : S), c, c⁻¹, t].Nodup ∧ ρ (t*c) ≠ ρ t * ρ c := by decide

#print axioms certificate
end Arche.Developments.ProductsDirectNormalComplement.Check03
