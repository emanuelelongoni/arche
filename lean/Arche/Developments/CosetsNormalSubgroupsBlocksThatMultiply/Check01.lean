import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.Perm.Fin

namespace Arche.Developments.CosetsNormalSubgroupsBlocksThatMultiply.Check01

abbrev P := Equiv.Perm (Fin 3)
def s : P := Equiv.swap 0 1
def u : P := Equiv.swap 0 2
def v : P := Equiv.swap 1 2
def t : P := finRotate 3
def H : Finset P := {1, s}
def coset (a : P) := H.image (a * ·)

theorem certificate :
    (∀ a ∈ H, ∀ b ∈ H, a * b ∈ H ∧ a⁻¹ ∈ H) ∧
    u ∈ coset u ∧ t ∈ coset u ∧ v ∈ coset v ∧ t⁻¹ ∈ coset v ∧
    v * u = t ∧ v * t = u ∧ t⁻¹ * u = s ∧ t⁻¹ * t = 1 ∧
    (v*u ∈ coset u ∧ v*u ∉ H ∧ v*u ∉ coset v) ∧
    (v*t ∈ coset u ∧ v*t ∉ H ∧ v*t ∉ coset v) ∧
    (t⁻¹*u ∈ H ∧ t⁻¹*u ∉ coset u ∧ t⁻¹*u ∉ coset v) ∧
    (t⁻¹*t ∈ H ∧ t⁻¹*t ∉ coset u ∧ t⁻¹*t ∉ coset v) := by
  repeat' apply And.intro
  all_goals decide

#print axioms certificate
end Arche.Developments.CosetsNormalSubgroupsBlocksThatMultiply.Check01
