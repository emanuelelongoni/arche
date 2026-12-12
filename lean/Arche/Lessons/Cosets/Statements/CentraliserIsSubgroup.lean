import Mathlib

namespace Arche.Lessons.Cosets.Statements.CentraliserIsSubgroup

open Subgroup

variable {G : Type*} [Group G]

/-- Source: grp.cosets.centraliser-is-subgroup. -/
theorem centraliserIsSubgroup (x : G) :
    ∃ C : Subgroup G, ∀ g : G, g ∈ C ↔ g * x = x * g :=
  ⟨centralizer {x}, fun _ => mem_centralizer_singleton_iff⟩

end Arche.Lessons.Cosets.Statements.CentraliserIsSubgroup
