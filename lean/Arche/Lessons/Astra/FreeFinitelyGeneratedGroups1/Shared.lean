import Mathlib

namespace Arche.Lessons.Astra.FreeFinitelyGeneratedGroups1.Shared

def exampleExists : Prop :=
  ∃ (G : Type) (_ : Group G) (a b : G) (N : Subgroup G) (_ : N.Normal),
    Subgroup.closure ({a,b} : Set G) = ⊤ ∧ ¬Group.FG N ∧
    Nonempty ((G ⧸ N) ≃* Multiplicative ℤ)

end Arche.Lessons.Astra.FreeFinitelyGeneratedGroups1.Shared
