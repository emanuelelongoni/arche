import Mathlib

namespace Arche.Lessons.Cosets.Statements.NormaliserUniversalProperty

open Subgroup

/-- Source: grp.cosets.normaliser-universal-property. -/
theorem normaliserUniversalProperty {G : Type*} [Group G] (H : Subgroup G) :
    ∃ N : Subgroup G,
      (∀ g : G, g ∈ N ↔ ∀ h : G, h ∈ H ↔ g * h * g⁻¹ ∈ H) ∧
      H ≤ N ∧
      (∀ K : Subgroup G, H ≤ K → ((H.subgroupOf K).Normal ↔ K ≤ N)) ∧
      (H.subgroupOf N).Normal ∧ (H.Normal ↔ N = ⊤) :=
  ⟨normalizer H, fun _ => mem_normalizer_iff, le_normalizer,
    fun _ h => normal_subgroupOf_iff_le_normalizer h,
    normal_in_normalizer, normalizer_eq_top_iff.symm⟩

end Arche.Lessons.Cosets.Statements.NormaliserUniversalProperty
