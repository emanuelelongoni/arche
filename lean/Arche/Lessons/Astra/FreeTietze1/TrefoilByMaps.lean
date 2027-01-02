import Arche.Lessons.Astra.FreeTietze1.Union
import Arche.Lessons.Astra.FreeTietze1.TrefoilDirect
open Filter Topology
namespace Arche.Lessons.Astra.FreeTietze1.TrefoilByMaps
open Set Shared Moves TrefoilMoves
theorem certificate : Claim := by
  obtain ⟨e,he⟩ := TrefoilDirect.direct
  have ox : Ok X {β} := by simp [Ok,Uses,β,X]; grind
  have oy : Ok Y {τ} := by simp [Ok,Uses,τ,Y]; grind
  have c := Union.disjoint ox oy (Set.toFinite _) (Set.toFinite _)
    (finite_singleton _) (finite_singleton _) (by simp [X,Y]) e
  refine ⟨e,c.weaken ?_,he⟩
  have h : X.ncard = 2 := by simp [X]
  have k : Y.ncard = 2 := by simp [Y]
  simp [h,k]

end Arche.Lessons.Astra.FreeTietze1.TrefoilByMaps
