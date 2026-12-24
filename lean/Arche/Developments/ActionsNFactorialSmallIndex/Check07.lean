import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.Data.Fintype.Pigeonhole

namespace Arche.Developments.ActionsNFactorialSmallIndex.Check07
open MulAction Subgroup Equiv
variable {G : Type*} [Group G]

lemma bound (H : Subgroup G) [H.FiniteIndex] :
    H.normalCore.relIndex H ∣ (H.index-1).factorial := by
  apply Nat.dvd_of_mul_dvd_mul_left H.index_pos
  rw [mul_comm H.index, relIndex_mul_index H.normalCore_le,
    Nat.mul_factorial_pred H.index_pos.ne']
  exact H.index_normalCore_dvd_factorial_index

theorem certificate (H : Subgroup G) [Finite G] (g : Nat.card G = 24) (h : Nat.card H = 8)
    (hn : ¬ H.Normal) : Nat.card H.normalCore = 4 := by
  have i : H.index = 3 := by rw [index_eq_card_div, g, h]
  have d := bound H
  rw [i] at d
  have ne : H.normalCore.relIndex H ≠ 1 := by
    intro e
    exact hn ((le_antisymm H.normalCore_le (relIndex_eq_one.mp e)) ▸ H.normalCore_normal)
  have two := (Nat.prime_two.eq_one_or_self_of_dvd _ d).resolve_left ne
  have tower := relIndex_mul_index H.normalCore_le
  rw [two, i] at tower
  have eq := H.normalCore.card_mul_index
  rw [← tower, g] at eq
  omega

#print axioms certificate
end Arche.Developments.ActionsNFactorialSmallIndex.Check07
