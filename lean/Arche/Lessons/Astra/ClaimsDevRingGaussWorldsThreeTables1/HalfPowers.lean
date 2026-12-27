import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevRingGaussWorldsThreeTables1.HalfPowers
open Finset Polynomial

/-- Fermat and the polynomial root bound give exactly half of the nonzero
classes. We also exhibit the existence of an integer representative and
state the quarter-power conclusion for every such integer. -/
theorem half (p : ℕ) [hp : Fact p.Prime] (h : p % 4 = 1) :
    (∃ c : ℤ, c ^ ((p-1)/2) ≡ -1 [ZMOD (p : ℤ)]) ∧
    #{x : ZMod p | x ≠ 0 ∧ x ^ ((p-1)/2) = -1} = (p-1)/2 ∧
    ∀ c : ℤ, c ^ ((p-1)/2) ≡ -1 [ZMOD (p : ℤ)] →
      (c ^ ((p-1)/4)) ^ 2 ≡ -1 [ZMOD (p : ℤ)] := by
  have := hp.out.two_le
  let n := (p-1)/2
  have hn : 0 < n := by unfold n; omega
  have hd : n * 2 = p-1 := by unfold n; omega
  let S (a : ZMod p) := univ.filter fun x => x ≠ 0 ∧ x ^ n = a
  have bound (a : ZMod p) : #(S a) ≤ n := by
    refine (card_le_card ?_).trans
      ((Multiset.toFinset_card_le _).trans (card_nthRoots n a))
    intro x hx
    exact Multiset.mem_toFinset.mpr ((mem_nthRoots hn).mpr (mem_filter.mp hx).2.2)
  have cover : (univ.erase (0 : ZMod p)) ⊆ S 1 ∪ S (-1) := by
    intro x hx
    have hx0 := (mem_erase.mp hx).1
    have sq : (x ^ n) ^ 2 = 1 := by
      rw [← pow_mul, hd, ZMod.pow_card_sub_one_eq_one hx0]
    simpa [S, hx0] using sq_eq_one_iff.mp sq
  have total := (card_le_card cover).trans (card_union_le _ _)
  rw [card_erase_of_mem (mem_univ _), card_univ, ZMod.card] at total
  have count : #(S (-1)) = n := by
    have := bound 1
    have := bound (-1)
    omega
  refine ⟨?_, count, ?_⟩
  · obtain ⟨x,hx⟩ := card_pos.mp (hn.trans_eq count.symm)
    refine ⟨(x.val : ℤ), ?_⟩
    rw [← ZMod.intCast_eq_intCast_iff, Int.cast_pow, Int.cast_natCast,
      ZMod.natCast_zmod_val, Int.cast_neg, Int.cast_one]
    exact (mem_filter.mp hx).2.2
  · intro c hc
    rw [← pow_mul, show (p-1)/4*2 = (p-1)/2 by omega]
    exact hc

end Arche.Lessons.Astra.ClaimsDevRingGaussWorldsThreeTables1.HalfPowers
