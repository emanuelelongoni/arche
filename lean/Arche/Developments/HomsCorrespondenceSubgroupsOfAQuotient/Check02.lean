import Mathlib.Data.ZMod.Basic

namespace Arche.Developments.HomsCorrespondenceSubgroupsOfAQuotient.Check02

abbrev Z := ZMod 12
def f (x : Z) := 3 * x
def pre (Y : Finset Z) := Finset.univ.filter fun x => f x ∈ Y

theorem certificate :
    (pre (({1} : Finset Z).image f)).card = 3 ∧
    (pre (({0, 6} : Finset Z).image f)).card = 6 ∧
    ((pre {0, 2, 4, 6, 8, 10}).image f).card = 2 := by
  decide

#print axioms certificate

end Arche.Developments.HomsCorrespondenceSubgroupsOfAQuotient.Check02
