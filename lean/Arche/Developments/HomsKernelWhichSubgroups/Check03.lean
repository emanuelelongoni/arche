import Mathlib.Data.ZMod.Basic

set_option autoImplicit false
namespace Arche.Developments.HomsKernelWhichSubgroups.Check03

abbrev f (x : ZMod 12) := 8*x

theorem certificate :
    f 2 = f 5 ∧ f 7 ≠ f 5 ∧ f 8 = f 5 ∧ f 9 ≠ f 5 := by
  have criterion (x : ZMod 12) : f x = f 5 ↔ x - 5 ∈ ({0,3,6,9} : Finset (ZMod 12)) := by
    rw [← sub_eq_zero, f, f, ← mul_sub]
    exact (by decide : ∀ t : ZMod 12, 8*t = 0 ↔ t ∈ ({0,3,6,9} : Finset (ZMod 12))) _
  simp only [ne_eq, criterion]
  decide

#print axioms certificate
end Arche.Developments.HomsKernelWhichSubgroups.Check03
