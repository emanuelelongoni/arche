import Mathlib

namespace Arche.Lessons.Cosets.Statements.Poincare

variable {G : Type*} [Group G]

/-- Source: grp.cosets.poincare. The two-subgroup bound and finite-index conclusion,
together with preservation of finite index under finite intersections. -/
theorem poincare :
    (∀ H K : Subgroup G, H.index ≠ 0 → K.index ≠ 0 →
      (H ⊓ K).index ≠ 0 ∧ (H ⊓ K).index ≤ H.index * K.index) ∧
      (∀ (n : ℕ) (family : Fin n → Subgroup G), (∀ i, (family i).index ≠ 0) →
        (⨅ i, family i).index ≠ 0) :=
  ⟨fun _ _ hH hK => ⟨Subgroup.index_inf_ne_zero hH hK, Subgroup.index_inf_le⟩,
    fun _ _ finite => Subgroup.index_iInf_ne_zero finite⟩

end Arche.Lessons.Cosets.Statements.Poincare
