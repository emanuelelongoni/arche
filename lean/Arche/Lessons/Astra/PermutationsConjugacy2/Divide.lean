import Arche.Lessons.Permutations.Conjugacy
import Mathlib
namespace Arche.Lessons.Astra.PermutationsConjugacy2.Divide
open Equiv Arche.Lessons.Permutations.Conjugacy Arche.Lessons.Permutations.OrderAndCycleType

/-- Index i records cycles of length i+1, including singleton orbits at i=0. -/
theorem certificate {n : ℕ} (p : Perm (Fin n)) :
    Nat.card (Subgroup.centralizer {p}) =
      ∏ i : Fin n, (i.val+1)^(p.partition.parts.count (i.val+1)) *
        (p.partition.parts.count (i.val+1)).factorial := by
  let C := Subgroup.centralizer ({p} : Set (Perm (Fin n)))
  obtain ⟨template,h⟩ := orderCycleTemplatePresentsEveryPermutation p
  have weight := (orderCycleFullMultiplicityWeight p).trans (Fintype.card_fin n).symm
  have byType := orderCycleTemplateCountByFibres weight template
  rw [h, ← conjugacyClassIndexSameType p] at byType
  have byCosets := C.index_mul_card
  rw [Nat.card_perm, Nat.card_eq_fintype_card (α := Fin n)] at byCosets
  exact Nat.mul_left_cancel C.index_pos (byCosets.trans byType.symm)
end Arche.Lessons.Astra.PermutationsConjugacy2.Divide
