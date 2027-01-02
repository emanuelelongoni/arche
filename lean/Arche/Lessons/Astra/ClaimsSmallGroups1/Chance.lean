import Arche.Lessons.Cosets.Statements.CommutingProbability

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsSmallGroups1.Chance
noncomputable section

open Arche.Lessons.Cosets.Statements.CommutingProbability
open Arche.Lessons.Cosets.CentreAndCentralisers

theorem certificate (G : Type*) [Group G] [Finite G] (h : ¬ ∀ a b : G, a*b = b*a) :
    commProb G ≤ 5/8 ∧ (¬ ∀ a b : DihedralGroup 4, a*b = b*a) ∧
    commProb (DihedralGroup 4) = 5/8 := by
  refine ⟨(commutingProbability h).2.2.2.2.2.2.2.2, by decide, ?_⟩
  have hc : Nat.card (DihedralGroup 4) = 8 := by rw [Nat.card_eq_fintype_card]; decide
  unfold commProb
  rw [hc]
  exact centreExercise22OrderEightChecks.2.2

end
end Arche.Lessons.Astra.ClaimsSmallGroups1.Chance
