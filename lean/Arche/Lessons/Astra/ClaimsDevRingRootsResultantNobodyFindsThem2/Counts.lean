import Mathlib
open Polynomial
namespace Arche.Lessons.Astra.ClaimsDevRingRootsResultantNobodyFindsThem2.Counts

theorem how_many_common_roots :
    {z : ℂ | z^4 - 1 = 0 ∧ z^6 - 1 = 0}.ncard = 2 ∧
    {z : ℂ | z^2 + 1 = 0 ∧ z^3 + 1 = 0}.ncard = 0 ∧
    {z : ℂ | z^3 - 1 = 0 ∧ z^9 - 1 = 0}.ncard = 3 ∧
    {z : ℂ | z^4 - 1 = 0 ∧ z^6 - 1 = 0} = {1, -1} ∧
    {z : ℂ | z^2 + 1 = 0 ∧ z^3 + 1 = 0} = ∅ ∧
    {z : ℂ | z^3 - 1 = 0 ∧ z^9 - 1 = 0} = (nthRootsFinset 3 (1 : ℂ) : Set ℂ) := by
  classical
  have a : {z : ℂ | z^4 - 1 = 0 ∧ z^6 - 1 = 0} = {1, -1} := by
    ext z
    simp only [Set.mem_ofPred, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h, k⟩
      have e : (z - 1)*(z + 1) = 0 := by linear_combination k - z^2 * h
      simpa [sub_eq_zero, add_eq_zero_iff_eq_neg] using mul_eq_zero.mp e
    · rintro (rfl | rfl) <;> norm_num
  have b : {z : ℂ | z^2 + 1 = 0 ∧ z^3 + 1 = 0} = ∅ := by
    ext z
    simp only [Set.mem_ofPred, Set.mem_empty_iff_false, iff_false]
    rintro ⟨h,k⟩
    have e : z = 1 := by linear_combination z * h - k
    norm_num [e] at h
  have c : {z : ℂ | z^3 - 1 = 0 ∧ z^9 - 1 = 0} = (nthRootsFinset 3 (1 : ℂ) : Set ℂ) := by
    ext z
    simp only [Set.mem_ofPred, Finset.mem_coe, mem_nthRootsFinset (by decide : 0 < 3),
      sub_eq_zero, and_iff_left_iff_imp]
    intro h
    rw [show 9 = 3*3 by decide, pow_mul, h, one_pow]
  refine ⟨?_, ?_, ?_, a, b, c⟩
  · rw [a, Set.ncard_pair (by norm_num : (1 : ℂ) ≠ -1)]
  · rw [b, Set.ncard_empty]
  · rw [c, Set.ncard_coe_finset]
    exact (Complex.isPrimitiveRoot_exp 3 (by decide)).card_nthRootsFinset

end Arche.Lessons.Astra.ClaimsDevRingRootsResultantNobodyFindsThem2.Counts
