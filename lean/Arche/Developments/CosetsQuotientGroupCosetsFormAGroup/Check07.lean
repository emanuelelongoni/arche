import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.GroupTheory.OrderOfElement

namespace Arche.Developments.CosetsQuotientGroupCosetsFormAGroup.Check07

theorem certificate :
    (∀ (G : Type*) [Group G] (N : Subgroup G) [N.Normal], N.index = 10 →
      ∀ g : G, g ^ 10 ∈ N ∧ g ^ 20 ∈ N ∧ (g ^ 3 ∈ N → g ∈ N)) ∧
    (AddSubgroup.zmultiples (10 : ℤ)).index = 10 ∧
    10 • (1 : ℤ) ≠ 0 ∧ 5 • (1 : ℤ) ∉ AddSubgroup.zmultiples (10 : ℤ) ∧
    2 • (1 : ℤ) ∉ AddSubgroup.zmultiples (10 : ℤ) := by
  constructor
  · intro G _ N _ h g
    have t := N.pow_index_mem g
    rw [h] at t
    refine ⟨t, ?_, fun c => ?_⟩
    · rw [show 20 = 10 * 2 by decide, pow_mul]
      exact N.pow_mem t 2
    · have h9 := N.pow_mem c 3
      rw [← pow_mul] at h9
      rw [show 10 = 3 * 3 + 1 by decide, pow_succ] at t
      exact (N.mul_mem_cancel_left h9).mp t
  · simp only [Int.index_zmultiples, Int.mem_zmultiples_iff]
    decide

#print axioms certificate
end Arche.Developments.CosetsQuotientGroupCosetsFormAGroup.Check07
