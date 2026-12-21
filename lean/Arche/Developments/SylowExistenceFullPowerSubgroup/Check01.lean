import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Data.ZMod.Basic
namespace Arche.Developments.SylowExistenceFullPowerSubgroup.Check01
open Equiv
abbrev P := Perm (Fin 3)
abbrev F := Perm (Fin 4)
abbrev V := ZMod 2 × ZMod 2
def four (g : F) := g^4 = 1 ∧ g^2 ≠ 1
set_option maxHeartbeats 1600000 in
theorem certificate :
    Fintype.card V = 4 ∧ Fintype.card (ZMod 6) = 6 ∧ Fintype.card P = 6 ∧
    (Finset.univ.filter fun g : F => g.sign = 1).card = 12 ∧ Fintype.card (ZMod 4) = 4 ∧
    (4 ∣ 4 ∧ ¬ 8 ∣ 4) ∧ (2 ∣ 6 ∧ ¬ 4 ∣ 6) ∧ (4 ∣ 12 ∧ ¬ 8 ∣ 12) ∧
    (∀ v : V, v + v = 0) ∧
    (∃ x : ZMod 6, x ≠ 0 ∧ x + x = 0) ∧
    (∃ g : P, g ≠ 1 ∧ g^2 = 1) ∧
    (∀ g : F, g.sign = 1 → ¬ four g) ∧
    (∃ x : ZMod 4, x+x ≠ 0 ∧ x+x+(x+x) = 0) := by
  unfold four
  decide
#print axioms certificate
end Arche.Developments.SylowExistenceFullPowerSubgroup.Check01
