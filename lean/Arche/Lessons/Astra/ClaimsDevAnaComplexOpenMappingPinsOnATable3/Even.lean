import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaComplexOpenMappingPinsOnATable3.Even
open Polynomial

theorem certificate (n : ℕ) (hn : 0 < n) (c : ℂ) (hc : ‖c‖ = 1) :
    (nthRootsFinset n c).card = n ∧
    (∀ p ∈ nthRootsFinset n c, ‖p‖ = 1) ∧
    IsGreatest ((fun z : ℂ => ∏ p ∈ nthRootsFinset n c, dist z p) '' {z | ‖z‖ = 1}) 2 := by
  classical
  have ne : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc]; norm_num)
  have nd := (Complex.isPrimitiveRoot_exp n hn.ne').nthRoots_nodup ne
  have pins : (nthRootsFinset n c).val = (X^n - C c).roots := by
    rw [nthRootsFinset_def, ← Multiset.toFinset_eq nd]
    rfl
  have split := IsAlgClosed.splits (X^n - C c)
  have fact : X^n - C c = ∏ p ∈ nthRootsFinset n c, (X-C p) := by
    rw [Finset.prod_eq_multiset_prod, pins]
    exact split.eq_prod_roots_of_monic (monic_X_pow_sub_C c hn.ne')
  have prod (z : ℂ) : ∏ p ∈ nthRootsFinset n c, dist z p = ‖z^n-c‖ := by
    have val := congrArg (fun q : ℂ[X] => ‖q.eval z‖) fact
    simpa [eval_prod, norm_prod, dist_eq_norm] using val.symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← Finset.card_val, pins, ← split.natDegree_eq_card_roots, natDegree_X_pow_sub_C]
  · intro p hp
    apply (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').mp
    rw [← norm_pow, (mem_nthRootsFinset hn c).mp hp, hc]
  · obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (-c) hn
    refine ⟨z, (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').mp ?_, ?_⟩
    · rw [← norm_pow, hz, norm_neg, hc]
    · dsimp only
      rw [prod, hz, show -c-c = -(2*c) by ring, norm_neg, norm_mul, hc]
      norm_num
  · rintro _ ⟨z, hz, rfl⟩
    change ‖z‖ = 1 at hz
    dsimp only
    rw [prod]
    exact (norm_sub_le _ _).trans (by rw [norm_pow, hz, hc, one_pow]; norm_num)

end Arche.Lessons.Astra.ClaimsDevAnaComplexOpenMappingPinsOnATable3.Even
