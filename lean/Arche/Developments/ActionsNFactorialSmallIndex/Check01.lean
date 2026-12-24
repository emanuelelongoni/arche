import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.Data.Fintype.Pigeonhole

namespace Arche.Developments.ActionsNFactorialSmallIndex.Check01
open MulAction Subgroup Equiv
variable {G : Type*} [Group G]

theorem certificate (H : Subgroup G) [Finite G] (g : Nat.card G = 12) (h : Nat.card H = 4) :
    let f := toPermHom G (G ⧸ H)
    Nat.card f.range = 12 / Nat.card f.ker ∧ Nat.card f.range ≤ 6 ∧
    2 ≤ Nat.card f.ker ∧ Nat.card f.ker ≠ 1 ∧ 12 / 2 ≤ (6 : ℕ) := by
  intro f
  have i : H.index = 3 := by rw [index_eq_card_div, g, h]
  have b := H.index_normalCore_dvd_factorial_index
  rw [i, normalCore_eq_ker, index_ker] at b
  have le : Nat.card f.range ≤ 6 := Nat.le_of_dvd (by decide) b
  have e := f.ker.card_mul_index
  rw [index_ker, g] at e
  have low : 2 ≤ Nat.card f.ker := by
    by_contra! small
    have := Nat.mul_le_mul (show Nat.card f.ker ≤ 1 by omega) le
    rw [e] at this
    contradiction
  exact ⟨by rw [← index_ker, index_eq_card_div, g], le, low, by omega, by decide⟩

#print axioms certificate
end Arche.Developments.ActionsNFactorialSmallIndex.Check01
