import Mathlib

namespace Arche.Lessons.Cosets.Statements.NormalClosure

open Subgroup

variable {G : Type*} [Group G]

/-- Source: grp.cosets.normal-closure. -/
theorem normalClosure (S : Set G) :
    Subgroup.normalClosure S = closure {x : G | ∃ g : G, ∃ s ∈ S, x = g * s * g⁻¹} ∧
      IsLeast {N : Subgroup G | N.Normal ∧ S ⊆ (N : Set G)} (Subgroup.normalClosure S) := by
  refine ⟨?_, ⟨inferInstance, subset_normalClosure⟩, ?_⟩
  · unfold Subgroup.normalClosure
    congr 1
    ext x
    rw [Group.mem_conjugatesOfSet_iff]
    constructor
    · rintro ⟨s, hs, h⟩
      obtain ⟨g, hg⟩ := isConj_iff.mp h
      exact ⟨g, s, hs, hg.symm⟩
    · rintro ⟨g, s, hs, rfl⟩
      exact ⟨s, hs, isConj_iff.mpr ⟨g, rfl⟩⟩
  · intro N hN
    let _ : N.Normal := hN.1
    exact normalClosure_le_normal hN.2

end Arche.Lessons.Cosets.Statements.NormalClosure
