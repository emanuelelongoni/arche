import Mathlib

namespace Arche.Lessons.Cosets.Statements.SubgroupTimesNormal

open Subgroup MulOpposite
open scoped Pointwise

variable {G : Type*} [Group G]

private theorem leftAndRightNormalCosets (N : Subgroup G) [nNormal : N.Normal] (g : G) :
    g • (N : Set G) = op g • (N : Set G) := by
  ext x
  constructor
  · intro hx
    obtain ⟨n, hn, rfl⟩ := Set.mem_smul_set.mp hx
    exact Set.mem_smul_set.mpr ⟨g * n * g⁻¹, nNormal.conj_mem n hn g,
      by change g * n * g⁻¹ * g = g * n; group⟩
  · intro hx
    obtain ⟨n, hn, rfl⟩ := Set.mem_smul_set.mp hx
    have stays : g⁻¹ * n * g ∈ N := by
      simpa only [inv_inv] using nNormal.conj_mem n hn g⁻¹
    exact Set.mem_smul_set.mpr ⟨g⁻¹ * n * g, stays, by change g * (g⁻¹ * n * g) = n * g; group⟩

/-- Source: grp.cosets.subgroup-times-normal. -/
theorem subgroupTimesNormal (H N : Subgroup G) [N.Normal] :
    (∀ h ∈ H, h • (N : Set G) = op h • (N : Set G)) ∧
    (H : Set G) * (N : Set G) = (N : Set G) * (H : Set G) ∧
    (↑(H ⊔ N) : Set G) = (H : Set G) * (N : Set G) ∧
    (N.subgroupOf (H ⊔ N)).Normal ∧ ((H ⊓ N).subgroupOf H).Normal ∧
    (∀ [H.Normal], (H ⊔ N).Normal) ∧
    (∀ [Finite H] [Finite N], ((H : Set G) * (N : Set G)).ncard =
      Nat.card H * Nat.card N / Nat.card (H ⊓ N : Subgroup G)) := by
  refine ⟨fun h _ => leftAndRightNormalCosets N h, set_mul_normal_comm _ _,
    mul_normal H N, inferInstance, ?_, fun [H.Normal] => inferInstance, fun [Finite H] [Finite N] => ?_⟩
  · rw [Subgroup.inf_subgroupOf_left]
    infer_instance
  · let : Finite (H ⊓ N : Subgroup G) :=
      Finite.of_injective _ (inclusion_injective (inf_le_left : H ⊓ N ≤ H))
    have step := relIndex_mul_card (H := N) (K := H)
    rw [inf_comm N H] at step
    have size := relIndex_mul_card (H := N) (K := H ⊔ N)
    rw [inf_eq_left.mpr le_sup_right, relIndex_sup_right] at size
    rw [← mul_normal H N]
    change Nat.card (H ⊔ N : Subgroup G) =
      Nat.card H * Nat.card N / Nat.card (H ⊓ N : Subgroup G)
    rw [← step, ← size]
    rw [mul_right_comm, Nat.mul_div_cancel _ Nat.card_pos]

end Arche.Lessons.Cosets.Statements.SubgroupTimesNormal
