import Mathlib
import Arche.Lessons.Cosets.IndexTwo

namespace Arche.Lessons.Cosets.Statements.IndexTwoMeetsFiniteSubgroupProduct

open Arche.Lessons.Cosets.IndexTwo (twoPointExhaustion indexTwoLeftExhaustion indexTwoLeftCosetIsComplement indexTwoRightCosetIsComplement productWithIndexTwoOutside)

open Subgroup MulOpposite
open scoped Pointwise

variable {G : Type*} [Group G]

theorem cutIndex (H K : Subgroup G) (idx : H.index = 2) :
    H.relIndex K = 2 ↔ ¬ K ≤ H := by
  let : H.Normal := normal_of_index_eq_two idx
  have dvd := relIndex_dvd_index_of_normal (H := H) (K := K)
  rw [idx] at dvd
  rcases (Nat.dvd_prime Nat.prime_two).mp dvd with one | two
  · simp [one, relIndex_eq_one.mp one]
  · have hn : ¬ K ≤ H := fun h => by have := relIndex_eq_one.mpr h; omega
    simp [two, hn]

theorem halfSize (H K : Subgroup G) (two : H.relIndex K = 2) :
    Nat.card (K ⊓ H : Subgroup G) * 2 = Nat.card K := by
  simpa [two, inf_comm, mul_comm] using (relIndex_mul_card (H := H) (K := K))

/-- Source: grp.cosets.index-two-meets-finite-subgroup-product. -/
theorem indexTwoMeetsFiniteSubgroupProduct [Finite G] (H K : Subgroup G) (idx : H.index = 2)
    (outside : ¬ K ≤ H) :
    (K : Set G) * (H : Set G) = Set.univ ∧ Nat.card (K ⊓ H : Subgroup G) * 2 = Nat.card K := by
  obtain ⟨k, hk, hn⟩ := not_le_iff_exists_mem_notMem.mp outside
  exact ⟨(productWithIndexTwoOutside H K idx hk hn).1, halfSize H K ((cutIndex H K idx).mpr outside)⟩

end Arche.Lessons.Cosets.Statements.IndexTwoMeetsFiniteSubgroupProduct
