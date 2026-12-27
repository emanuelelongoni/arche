import Mathlib
open Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevChemShapesThirdChangeThreeBottles2.Six
-- The residue 0 represents place 6.
abbrev I := Fin 6
def act (g : I × Bool) (i : I) := if g.2 then g.1 - i else g.1 + i
def triple (k : I) : Finset I := {1,2,k}

theorem certificate :
    (∀ i : I, act (3,true) i = (![3,2,1,0,5,4] : I → I) i) ∧
    (triple 3).image (act (3,true)) = triple 0 ∧
    ∀ k : I, ((∃ g, (triple 3).image (act g) = triple k) ↔ k = 3 ∨ k = 0) := by
  decide +kernel
end Arche.Lessons.Astra.ClaimsDevChemShapesThirdChangeThreeBottles2.Six
