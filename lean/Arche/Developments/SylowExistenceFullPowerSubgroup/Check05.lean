import Mathlib.Data.Nat.Choose.Basic
namespace Arche.Developments.SylowExistenceFullPowerSubgroup.Check05
theorem certificate : Nat.choose 6 2 % 2 = 1 ∧ Nat.choose 20 4 % 2 = 1 ∧
    Nat.choose 45 9 % 3 = 2 ∧ Nat.choose 12 2 % 4 = 2 ∧ Nat.choose 18 3 % 9 = 6 := by
  decide +kernel
#print axioms certificate
end Arche.Developments.SylowExistenceFullPowerSubgroup.Check05
