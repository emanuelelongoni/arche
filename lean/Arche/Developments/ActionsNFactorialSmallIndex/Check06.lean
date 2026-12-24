import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.Data.Fintype.Pigeonhole

namespace Arche.Developments.ActionsNFactorialSmallIndex.Check06
open MulAction Subgroup Equiv
variable {G : Type*} [Group G]

theorem certificate (H : Subgroup G) [H.FiniteIndex] (hi : 1 < H.index) :
    ((Infinite G ∨ (Finite G ∧ ¬ Nat.card G ∣ H.index.factorial)) →
      H.normalCore ≠ ⊥ ∧ H.normalCore ≠ ⊤) ∧
    (¬ 24 ∣ Nat.factorial 3) ∧ 24 ∣ Nat.factorial 4 ∧ (¬ 36 ∣ Nat.factorial 4) ∧
    60 ∣ Nat.factorial 5 ∧ (Infinite G → H.index = 7 → H.normalCore ≠ ⊥) ∧
    48 ∣ Nat.factorial 6 ∧ (¬ 25 ∣ Nat.factorial 5) := by
  have test (h : Infinite G ∨ (Finite G ∧ ¬ Nat.card G ∣ H.index.factorial)) :
      H.normalCore ≠ ⊥ := by
    intro e
    have d := H.index_normalCore_dvd_factorial_index
    rw [e, index_bot] at d
    rcases h with inf | ⟨_,bad⟩
    · exact (Nat.pos_of_dvd_of_pos d (Nat.factorial_pos _)).ne' Nat.card_eq_zero_of_infinite
    exact bad d
  refine ⟨fun h => ⟨test h, fun e => ?_⟩, by decide, by decide, by decide, by decide,
    fun inf _ => test (.inl inf), by decide, by decide⟩
  exact hi.ne' (index_eq_one.mpr (top_unique (e ▸ H.normalCore_le)))

#print axioms certificate
end Arche.Developments.ActionsNFactorialSmallIndex.Check06
