import Mathlib

namespace Arche.Lessons.Cosets.Statements.SetProductLaws

open MulOpposite
open scoped Pointwise

variable {G : Type*} [Group G]

/-- Source: grp.cosets.set-product-laws. The five laws for pointwise subset products,
using the usual left and right translations. -/
theorem setProductLaws (S T U : Set G) (a b : G) :
    ((S * T) * U = S * (T * U) ∧
      (S * T) * U = {x | ∃ s ∈ S, ∃ t ∈ T, ∃ u ∈ U, s * t * u = x} ∧
      (a * b) • S = a • (b • S) ∧
      op b • (op a • S) = op (a * b) • S ∧
      op b • (a • S) = a • (op b • S)) ∧
    ((1 : G) • S = S ∧ op (1 : G) • S = S) ∧
    ((S * T)⁻¹ = T⁻¹ * S⁻¹ ∧ S⁻¹⁻¹ = S) ∧
    (a⁻¹ • (a • S) = S ∧ op a⁻¹ • (op a • S) = S ∧
      (a • S = a • T ↔ S = T) ∧ (a • S ⊆ a • T ↔ S ⊆ T) ∧
      (op a • S = op a • T ↔ S = T) ∧ (op a • S ⊆ op a • T ↔ S ⊆ T)) ∧
    (∀ H : Subgroup G,
      (∀ h ∈ H, h • (H : Set G) = (H : Set G) ∧ op h • (H : Set G) = (H : Set G)) ∧
      (H : Set G) * (H : Set G) = (H : Set G) ∧ (H : Set G)⁻¹ = (H : Set G)) := by
  have undoLeft (V : Set G) : a⁻¹ • (a • V) = V := by
    rw [leftCoset_assoc, inv_mul_cancel, one_leftCoset]
  have undoRight (V : Set G) : op a⁻¹ • (op a • V) = V := by
    rw [rightCoset_assoc, mul_inv_cancel, rightCoset_one]
  have leftSubset (V W : Set G) : a • V ⊆ a • W ↔ V ⊆ W := by
    refine ⟨fun h => ?_, Set.image_mono⟩
    have moved : a⁻¹ • (a • V) ⊆ a⁻¹ • (a • W) := Set.image_mono h
    simpa only [undoLeft] using moved
  have rightSubset (V W : Set G) : op a • V ⊆ op a • W ↔ V ⊆ W := by
    refine ⟨fun h => ?_, Set.image_mono⟩
    have moved : op a⁻¹ • (op a • V) ⊆ op a⁻¹ • (op a • W) := Set.image_mono h
    simpa only [undoRight] using moved
  refine ⟨⟨mul_assoc S T U, ?_, (leftCoset_assoc S a b).symm,
    rightCoset_assoc S a b, leftCoset_rightCoset S a b⟩,
    ⟨one_leftCoset S, rightCoset_one S⟩, ⟨mul_inv_rev S T, inv_inv S⟩,
    ⟨undoLeft S, undoRight S, ?_, leftSubset S T, ?_, rightSubset S T⟩, ?_⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨st, hst, u, hu, rfl⟩ := Set.mem_mul.mp hx
      obtain ⟨s, hs, t, ht, rfl⟩ := Set.mem_mul.mp hst
      exact ⟨s, hs, t, ht, u, hu, rfl⟩
    · rintro ⟨s, hs, t, ht, u, hu, rfl⟩
      exact Set.mul_mem_mul (Set.mul_mem_mul hs ht) hu
  · exact ⟨fun h => by simpa only [undoLeft] using congrArg (fun V : Set G => a⁻¹ • V) h,
      congrArg (fun V : Set G => a • V)⟩
  · exact ⟨fun h => by simpa only [undoRight] using congrArg (fun V : Set G => op a⁻¹ • V) h,
      congrArg (fun V : Set G => op a • V)⟩
  · intro H
    refine ⟨fun h hh => ⟨leftCoset_mem_leftCoset H hh, rightCoset_mem_rightCoset H hh⟩,
      Set.Subset.antisymm ?_ (Set.subset_mul_right _ H.one_mem), inv_coe_set⟩
    intro x hx
    obtain ⟨s, hs, t, ht, rfl⟩ := Set.mem_mul.mp hx
    exact H.mul_mem hs ht

end Arche.Lessons.Cosets.Statements.SetProductLaws
