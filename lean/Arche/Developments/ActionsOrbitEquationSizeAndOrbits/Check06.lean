import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

namespace Arche.Developments.ActionsOrbitEquationSizeAndOrbits.Check06
open MulAction
open scoped Classical

abbrev P := Equiv.Perm (Fin 7)
def g : P := Equiv.swap 0 1 * Equiv.swap 2 3 * Equiv.swap 3 4

theorem period : orderOf g = 6 := by
  rw [orderOf_eq_iff (by decide : 0 < 6)]
  exact ⟨by decide, by decide⟩

local instance : AddAction ℤ (Fin 7) where
  vadd n x := (g ^ n) x
  zero_vadd x := by change (g ^ (0 : ℤ)) x = x; rw [zpow_zero]; rfl
  add_vadd m n x := by
    change (g ^ (m+n)) x = (g ^ m) ((g ^ n) x)
    rw [zpow_add]; rfl

theorem certificate :
    AddAction.stabilizer ℤ (0 : Fin 7) = AddSubgroup.zmultiples 2 ∧
    AddAction.stabilizer ℤ (2 : Fin 7) = AddSubgroup.zmultiples 3 ∧
    AddAction.stabilizer ℤ (5 : Fin 7) = AddSubgroup.zmultiples 1 ∧
    (AddAction.stabilizer ℤ (0 : Fin 7)).index = 2 ∧
    (AddAction.stabilizer ℤ (2 : Fin 7)).index = 3 ∧
    (AddAction.stabilizer ℤ (5 : Fin 7)).index = 1 := by
  have key (n : ℤ) :
      ((g ^ n) 0 = 0 ↔ 2 ∣ n) ∧ ((g ^ n) 2 = 2 ↔ 3 ∣ n) ∧ (g ^ n) 5 = 5 := by
    have e := zpow_mod_orderOf g n
    rw [period] at e
    rw [← e]
    norm_num
    have lo : 0 ≤ n % 6 := by omega
    have hi : n % 6 < 6 := by omega
    rw [show (2 ∣ n) ↔ 2 ∣ n % 6 by omega, show (3 ∣ n) ↔ 3 ∣ n % 6 by omega]
    interval_cases n % 6 <;> decide
  suffices h : AddAction.stabilizer ℤ (0 : Fin 7) = AddSubgroup.zmultiples 2 ∧
      AddAction.stabilizer ℤ (2 : Fin 7) = AddSubgroup.zmultiples 3 ∧
      AddAction.stabilizer ℤ (5 : Fin 7) = AddSubgroup.zmultiples 1 by
    exact ⟨h.1, h.2.1, h.2.2, by rw [h.1, h.2.1, h.2.2]; simp [Int.index_zmultiples]⟩
  refine ⟨?_, ?_, ?_⟩ <;> ext n <;> rw [Int.mem_zmultiples_iff]
  · exact (key n).1
  · exact (key n).2.1
  · exact iff_of_true (key n).2.2 (one_dvd _)

#print axioms certificate
end Arche.Developments.ActionsOrbitEquationSizeAndOrbits.Check06
