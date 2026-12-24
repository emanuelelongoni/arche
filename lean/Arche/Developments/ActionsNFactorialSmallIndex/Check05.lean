import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.Data.Fintype.Pigeonhole

namespace Arche.Developments.ActionsNFactorialSmallIndex.Check05
open MulAction Subgroup Equiv
variable {G : Type*} [Group G]

lemma bound (H : Subgroup G) [H.FiniteIndex] :
    H.normalCore.relIndex H ∣ (H.index-1).factorial := by
  apply Nat.dvd_of_mul_dvd_mul_left H.index_pos
  rw [mul_comm H.index, relIndex_mul_index H.normalCore_le,
    Nat.mul_factorial_pred H.index_pos.ne']
  exact H.index_normalCore_dvd_factorial_index

def row (g h : ℕ) :=
  let n := g / h
  (n, (n-1).factorial, Nat.gcd (n-1).factorial h)

theorem certificate (H : Subgroup G) [Finite G] :
    H.index = Nat.card G / Nat.card H ∧
    H.normalCore.relIndex H ∣ Nat.gcd (H.index-1).factorial (Nat.card H) ∧
    row 12 4 = (3,2,2) ∧ row 36 9 = (4,6,3) ∧
    row 75 25 = (3,2,1) ∧ row 56 8 = (7,720,8) :=
  ⟨H.index_eq_card_div, Nat.dvd_gcd (bound H) (H.normalCore.subgroupOf H).index_dvd_card,
    by decide⟩

#print axioms certificate
end Arche.Developments.ActionsNFactorialSmallIndex.Check05
