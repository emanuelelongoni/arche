import Mathlib.Data.ZMod.Basic

set_option autoImplicit false
namespace Arche.Developments.HomsKernelWhichSubgroups.Check08

def g (x : ZMod 3) : ZMod 3 := if x = 0 then 0 else 1

theorem certificate :
    g (0+1) = g 0 + g 1 ∧ g (1+1) ≠ g 1 + g 1 ∧
    g (1+2) ≠ g 1 + g 2 ∧ g (2+2) ≠ g 2 + g 2 ∧
    (∀ x, g x = 0 ↔ x = 0) ∧ ¬ Function.Injective g := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, fun h => ?_⟩
  exact (by decide : (1 : ZMod 3) ≠ 2) (h rfl)

#print axioms certificate
end Arche.Developments.HomsKernelWhichSubgroups.Check08
