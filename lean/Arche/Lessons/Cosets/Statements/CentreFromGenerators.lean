import Mathlib

namespace Arche.Lessons.Cosets.Statements.CentreFromGenerators

open Subgroup

variable {G : Type*} [Group G]

/-- Source: grp.cosets.centre-from-generators. -/
theorem centreFromGenerators (S : Set G) :
    center G ≤ centralizer S ∧ (closure S = ⊤ → center G = centralizer S) := by
  refine ⟨center_le_centralizer S, fun h => ?_⟩
  rw [← centralizer_closure, h]
  exact centralizer_univ.symm

end Arche.Lessons.Cosets.Statements.CentreFromGenerators
