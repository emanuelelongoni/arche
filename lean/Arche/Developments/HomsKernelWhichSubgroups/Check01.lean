import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Data.ZMod.Basic
import Mathlib.Basic.Real.Basic

set_option autoImplicit false
namespace Arche.Developments.HomsKernelWhichSubgroups.Check01

theorem certificate :
    (∀ x y : ZMod 10, 4 * (x + y) = 4*x + 4*y) ∧
    (¬ ∀ x y : ZMod 10, x + y + 1 = (x+1) + (y+1)) ∧
    (¬ ∀ x y : Equiv.Perm (Fin 3), (x*y)⁻¹ = x⁻¹*y⁻¹) ∧
    (∀ x y : ℝˣ, (x*y)^2 = x^2*y^2) ∧
    (∀ x : Equiv.Perm (Fin 3), ∀ k : ℤ, (x^k)⁻¹ = (x⁻¹)^k) := by
  refine ⟨fun _ _ => mul_add .., fun h => ?_, fun h => ?_, fun _ _ => mul_pow ..,
    fun _ _ => (inv_zpow ..).symm⟩
  · exact (by decide : (0 + 0 + 1 : ZMod 10) ≠ (0+1)+(0+1)) (h 0 0)
  · specialize h (Equiv.swap 0 1) (Equiv.swap 0 2)
    revert h
    decide

#print axioms certificate
end Arche.Developments.HomsKernelWhichSubgroups.Check01
