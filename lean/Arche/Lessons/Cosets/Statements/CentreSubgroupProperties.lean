import Mathlib

namespace Arche.Lessons.Cosets.Statements.CentreSubgroupProperties

open Subgroup

variable {G : Type*} [Group G]

/-- Source: grp.cosets.centre-subgroup-properties. -/
theorem centreSubgroupProperties :
    IsMulCommutative (center G) ∧ (center G).Normal ∧
      (∀ H : Subgroup G, H ≤ center G → H.Normal) ∧
      (center G = ⊤ ↔ IsMulCommutative G) :=
  ⟨inferInstance, inferInstance, fun H h => H.normal_of_le_center h, center_eq_top_iff⟩

end Arche.Lessons.Cosets.Statements.CentreSubgroupProperties
