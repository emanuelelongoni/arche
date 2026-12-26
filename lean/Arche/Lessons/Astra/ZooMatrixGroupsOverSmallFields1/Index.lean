import Arche.Lessons.Astra.ZooMatrixGroupsOverSmallFields1.Special

namespace Arche.Lessons.Astra.ZooMatrixGroupsOverSmallFields1.Index
open Special

/-- A subgroup of index two would contain every element of order three,
their negatives, and both central elements. -/
theorem no_twelve (H : Subgroup G) : Nat.card H ≠ 12 := by
  intro h
  have hi := H.card_mul_index
  rw [card,h] at hi
  have hs := Subgroup.sq_mem_of_index_two (H := H) (by omega)
  have hminus : (-1:G) ∈ H := sq ▸ hs a
  have ht (x : G) (hx : x ∈ three) : x ∈ H := by
    have hp := pow3 (powers.2.1 x hx).1
    have hm := hs (x^2)
    rw [← pow_mul, show 2 * 2 = 3 + 1 by rfl, pow_succ, hp, one_mul] at hm
    exact hm
  have he : (↑(({1,-1} ∪ three ∪ six) : Finset G) : Set G) ⊆ H := by
    intro x hx
    simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with ((rfl|rfl)|hx)|hx
    · exact H.one_mem
    · exact hminus
    · exact ht _ hx
    · obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
      simpa using H.mul_mem hminus (ht y hy)
  have hl := Set.ncard_le_ncard he
  rw [Set.ncard_coe_finset, show ({1,-1} ∪ three ∪ six : Finset G).card = 18 by decide] at hl
  exact (by decide : ¬ 18 ≤ 12) (h ▸ (show 18 ≤ Nat.card H from hl))

end Arche.Lessons.Astra.ZooMatrixGroupsOverSmallFields1.Index
