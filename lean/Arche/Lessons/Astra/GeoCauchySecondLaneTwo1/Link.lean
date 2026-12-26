import Arche.Lessons.Astra.GeoCauchySecondLaneTwo1.Opening
import Arche.Lessons.Polytopes.Football

open Set
namespace Arche.Lessons.Astra.GeoCauchySecondLaneTwo1.Link
open Arche.Lessons.GeoCauchy.Shared Arche.Lessons.Polytopes.Shared Opening

variable {P : Set E}
abbrev Nbr (x : Vert P) := {y : Vert P // (edgeGraph P).Adj x y}

def graph (x : Vert P) : SimpleGraph (Nbr x) where
  Adj a b := a ≠ b ∧ ∃ K, Facet P K ∧ x.val ∈ K ∧ a.val.val ∈ K ∧ b.val.val ∈ K
  symm := by
    constructor
    rintro a b ⟨ne,K,h,hx,ha,hb⟩
    exact ⟨ne.symm,K,h,hx,hb,ha⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

end Arche.Lessons.Astra.GeoCauchySecondLaneTwo1.Link
