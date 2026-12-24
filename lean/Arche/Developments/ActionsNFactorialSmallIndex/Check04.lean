import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.Data.Fintype.Pigeonhole

namespace Arche.Developments.ActionsNFactorialSmallIndex.Check04
open MulAction Subgroup Equiv
variable {G : Type*} [Group G]

abbrev S := Perm (Fin 3)
abbrev B := stabilizer S (2 : Fin 3)

theorem certificate :
    (∀ (G : Type*) [Group G] (H : Subgroup G) (h : G), h ∈ H →
      h • ((1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H)) ∧
    (swap 0 1 : S) ∈ B ∧
    (swap 0 1 : S) • ((swap 0 2 : S) : S ⧸ B) ≠ ((swap 0 2 : S) : S ⧸ B) ∧
    B.index = 3 ∧ B.index ≠ B.index - 1 ∧
    ((swap 0 2 : S) : S ⧸ B) ≠ ((1 : S) : S ⧸ B) := by
  have i : B.index = 3 := by rw [B, index_stabilizer_of_transitive, Nat.card_fin]
  refine ⟨?_, ?_, ?_, i, by omega, ?_⟩
  · intro G _ H h hh
    change ((↑(h*1) : G ⧸ H) = ↑(1 : G))
    rw [eq_comm, QuotientGroup.eq]
    simpa
  · change (swap 0 1 : S) 2 = 2
    decide
  · change ((↑((swap 0 1 : S) * (swap 0 2 : S)) : S ⧸ B) ≠ ↑(swap 0 2 : S))
    rw [Ne, QuotientGroup.eq, B, mem_stabilizer_iff, Perm.smul_def]
    decide
  · rw [Ne, QuotientGroup.eq, B, mem_stabilizer_iff, Perm.smul_def]
    decide

#print axioms certificate
end Arche.Developments.ActionsNFactorialSmallIndex.Check04
