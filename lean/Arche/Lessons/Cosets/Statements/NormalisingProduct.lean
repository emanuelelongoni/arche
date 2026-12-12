import Mathlib

namespace Arche.Lessons.Cosets.Statements.NormalisingProduct

open Subgroup

variable {G : Type*} [Group G]

open scoped Pointwise

/-- Source: grp.cosets.normalising-product. -/
theorem normalisingProduct (H K : Subgroup G) (h : K ≤ normalizer (H : Set G)) :
    ∃ P : Subgroup G, (P : Set G) = (H : Set G) * (K : Set G) ∧
      (P : Set G) = (K : Set G) * (H : Set G) ∧ H ≤ P ∧ (H.subgroupOf P).Normal := by
  refine ⟨H ⊔ K, coe_mul_of_right_le_normalizer_left H K h, ?_, le_sup_left, ?_⟩
  · rw [sup_comm H K]
    exact coe_mul_of_left_le_normalizer_right K H h
  · rw [sup_comm H K]
    exact normal_subgroupOf_sup_of_le_normalizer h

end Arche.Lessons.Cosets.Statements.NormalisingProduct
