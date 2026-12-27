import Arche.Lessons.Permutations.Conjugacy

namespace Arche.Lessons.Astra.PermutationsConjugacy2.Partitions
open Equiv Arche.Lessons.Permutations.Conjugacy

/-- The equivalence is the actual partition map, including singleton cycles.
Its inverse exists by the disjoint consecutive blocks construction. -/
theorem certificate :
    (∀ (X : Type*) [Fintype X] [DecidableEq X],
      ∃ e : ConjClasses (Perm X) ≃ Nat.Partition (Fintype.card X),
        ∀ p : Perm X, e (ConjClasses.mk p) = p.partition) ∧
    (∀ n : ℕ, Nat.card (ConjClasses (Perm (Fin n))) = Nat.card (Nat.Partition n)) ∧
    Nat.card (Nat.Partition 1) = 1 ∧ Nat.card (Nat.Partition 2) = 2 ∧
    Nat.card (Nat.Partition 3) = 3 ∧ Nat.card (Nat.Partition 4) = 5 ∧
    Nat.card (Nat.Partition 5) = 7 ∧ Nat.card (Nat.Partition 6) = 11 ∧
    Nat.card (Nat.Partition 7) = 15 ∧ Nat.card (Nat.Partition 8) = 22 := by
  refine ⟨fun X _ _ => ⟨conjugacyClassesByPartitions, fun p => rfl⟩,
    conjugacyClassNumberIsPartitionNumber, ?_⟩
  simpa only [Nat.card_eq_fintype_card] using conjugacyPartitionNumbersThroughEight

end Arche.Lessons.Astra.PermutationsConjugacy2.Partitions
