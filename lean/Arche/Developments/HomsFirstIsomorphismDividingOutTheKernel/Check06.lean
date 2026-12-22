import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.NAry

namespace Arche.Developments.HomsFirstIsomorphismDividingOutTheKernel.Check06

abbrev R := ZMod 12
def F (i : R) := Finset.univ.filter fun x : R => 4 * x = i
def sums := (F 4).image₂ (· + ·) (F 8)

theorem certificate :
    F 0 = {0,3,6,9} ∧ F 4 = {1,4,7,10} ∧ F 8 = {2,5,8,11} ∧
    sums = F 0 ∧ sums ≠ F 4 ∧ sums ≠ F 8 ∧ sums ≠ Finset.univ := by
  decide

#print axioms certificate
end Arche.Developments.HomsFirstIsomorphismDividingOutTheKernel.Check06
