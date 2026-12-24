import Arche.Lessons.Actions.CompareStabilisers

namespace Arche.Developments.ActionsCosetSpacesConjugateSubgroups.Check05
open Arche.Lessons.Actions.CompareStabilisers MulAction

-- The two uses of the transitive action theorem, not the location of the citations.
universe u
theorem certificate {G : Type u} [Group G] (X Y : Action.{u,u} G)
    (x : X.space) (y : Y.space) :
    (Same X Y ↔ Same (cosets (stabilizer G x)) (cosets (stabilizer G y))) ∧
    Function.Surjective (classify G) := by
  exact ⟨(s4 x y).trans (criterion _ _).symm, s5.2⟩
#print axioms certificate

end Arche.Developments.ActionsCosetSpacesConjugateSubgroups.Check05
