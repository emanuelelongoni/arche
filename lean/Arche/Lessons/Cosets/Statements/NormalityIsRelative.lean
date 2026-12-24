import Mathlib
import Arche.Lessons.Cosets.NormalCalculus
import Arche.Lessons.Cosets.Statements.NormalLatticeModular

namespace Arche.Lessons.Cosets.Statements.NormalityIsRelative

open Arche.Lessons.Cosets.NormalCalculus (ncConj ncCarrierSubgroup NC4 ncR ncS ncD4K ncD4V ncD4Reflection ncD4Middle)
open Arche.Lessons.Cosets.Statements.NormalLatticeModular (carrierNormal)

open Subgroup MulOpposite
open scoped Pointwise

variable {G : Type*} [Group G]

/-- Source: grp.cosets.normality-is-relative. -/
theorem normalityIsRelative :
    (∀ N H : Subgroup G, N ≤ H →
      (N.Normal → (N.subgroupOf H).Normal) ∧ (¬ (N.subgroupOf H).Normal → ¬ N.Normal)) ∧
    (∃ K N : Subgroup (DihedralGroup 4), K ≤ N ∧ (K.subgroupOf N).Normal ∧ N.Normal ∧ ¬ K.Normal) := by
  refine ⟨fun N H _ => ⟨fun hn => @Subgroup.normal_subgroupOf _ _ H N hn,
    fun h hn => h (@Subgroup.normal_subgroupOf _ _ H N hn)⟩,
    ncD4Reflection, ncD4Middle, ?_, ?_, carrierNormal _ _ _ (by decide), ?_⟩
  · exact (by decide : ncD4K ⊆ ncD4V)
  · have comm : ∀ x ∈ ncD4V, ∀ y ∈ ncD4V, x * y = y * x := by decide
    constructor
    intro x hx g
    change g.val * x.val * g.val⁻¹ ∈ ncD4K
    rw [comm g.val g.property x.val x.property, mul_inv_cancel_right]
    exact hx
  · intro hn
    exact (by decide : ncConj ncR ncS ∉ ncD4K)
      (hn.conj_mem ncS (by decide : ncS ∈ ncD4K) ncR)

end Arche.Lessons.Cosets.Statements.NormalityIsRelative
