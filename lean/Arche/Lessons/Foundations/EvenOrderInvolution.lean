import Mathlib

set_option autoImplicit false

namespace Arche.Lessons.Foundations.EvenOrderInvolution

open Finset

theorem exists_order_two (G : Type*) [Group G] [Fintype G]
    (he : Even (Fintype.card G)) : ∃ t : G, orderOf t = 2 := by
  classical
  by_contra h
  let N := (univ : Finset G).erase 1
  -- closed: inversion preserves N and undoes itself.
  have closed (x : G) (hx : x ∈ N) : x⁻¹ ∈ N ∧ (x⁻¹)⁻¹ = x := by
    exact ⟨mem_erase.mpr ⟨inv_ne_one.mpr (mem_erase.mp hx).1, mem_univ _⟩, inv_inv x⟩
  -- moves: a self-inverse member of N would have order two.
  have moves (x : G) (hx : x ∈ N) : x ≠ x⁻¹ := by
    intro eq
    have sq : x ^ 2 = 1 := by
      rw [pow_two, ← mul_inv_cancel x] -- replace only the identity
      exact congrArg (x * ·) eq
    exact h ⟨x, orderOf_eq_prime sq (mem_erase.mp hx).1⟩
  let pair : G → Finset G := fun x => {x, x⁻¹}
  let P := N.image pair
  -- pairs: count the distinct two-element sets in the partition of N.
  have pairs : N.card = 2 * P.card := by
    have size (s : Finset G) (hs : s ∈ P) : s.card = 2 := by
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hs
      exact card_pair (moves x hx)
    have same (s : Finset G) (hs : s ∈ P) (y : G) (hy : y ∈ s) : pair y = s := by
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hs
      rcases mem_insert.mp hy with rfl | hy
      · rfl
      · rw [mem_singleton.mp hy]
        unfold pair
        rw [(closed x hx).2, pair_comm]
    have separate : (P : Set (Finset G)).PairwiseDisjoint id := by
      intro s hs t ht ne
      exact disjoint_left.mpr fun y ys yt => ne ((same s hs y ys).symm.trans (same t ht y yt))
    have cover : P.biUnion id = N := by
      ext y
      constructor
      · intro hy
        obtain ⟨s, hs, ys⟩ := mem_biUnion.mp hy
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hs
        rcases mem_insert.mp ys with rfl | ys
        · exact hx
        · rw [mem_singleton.mp ys]
          exact (closed x hx).1
      · intro hy
        exact mem_biUnion.mpr ⟨pair y, mem_image_of_mem pair hy, mem_insert_self _ _⟩
    calc
      N.card = (P.biUnion id).card := congrArg Finset.card cover.symm
      _ = ∑ s ∈ P, s.card := card_biUnion separate
      _ = ∑ _s ∈ P, 2 := sum_congr rfl size
      _ = 2 * P.card := by simp [Nat.mul_comm]
  -- odd: restore the identity and contradict evenness.
  have odd : Odd (Fintype.card G) := by
    refine ⟨P.card, ?_⟩
    rw [← pairs]
    exact (card_erase_add_one (mem_univ (1 : G))).symm
  exact (Nat.not_even_iff_odd.mpr odd) he

end Arche.Lessons.Foundations.EvenOrderInvolution
