import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaComplexArgumentDogOnALeash1.Truncate

open Filter

theorem certificate (R : ℝ) (_hr : 0 < R) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ z : ℂ, ‖z‖ ≤ R →
      (∑ k ∈ Finset.range (n+1), z^k / (k.factorial : ℂ)) ≠ 0 := by
  have h := tendstoUniformlyOn_tsum_nat
    (f := fun k (z : ℂ) => z^k / (k.factorial : ℂ))
    (s := {z : ℂ | ‖z‖ ≤ R}) (NormedSpace.expSeries_div_hasSum_exp R).summable
    (by
      intro k z hz
      rw [norm_div,norm_pow,Complex.norm_natCast]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg z) hz k) (by positivity))
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (Metric.tendstoUniformlyOn_iff.mp h _ (Real.exp_pos (-R)))
  refine ⟨N,fun n hn z hz he => ?_⟩
  have ht := hN (n+1) (by omega) z hz
  rw [(NormedSpace.expSeries_div_hasSum_exp z).tsum_eq, ← Complex.exp_eq_exp_ℂ,
    he, dist_zero_right, Complex.norm_exp, Real.exp_lt_exp] at ht
  exact (neg_le.mp ((neg_le_abs z.re).trans ((Complex.abs_re_le_norm z).trans hz))).not_gt ht

end Arche.Lessons.Astra.ClaimsDevAnaComplexArgumentDogOnALeash1.Truncate
