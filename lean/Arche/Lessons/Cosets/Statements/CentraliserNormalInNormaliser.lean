import Mathlib

namespace Arche.Lessons.Cosets.Statements.CentraliserNormalInNormaliser

open Subgroup

variable {G : Type*} [Group G]

/-- Source: grp.cosets.centraliser-normal-in-normaliser. -/
theorem centraliserNormalInNormaliser (H : Subgroup G) :
    centralizer (H : Set G) ≤ normalizer (H : Set G) ∧
      ((centralizer (H : Set G)).subgroupOf (normalizer (H : Set G))).Normal :=
  ⟨centralizer_le_normalizer _, inferInstance⟩

end Arche.Lessons.Cosets.Statements.CentraliserNormalInNormaliser
