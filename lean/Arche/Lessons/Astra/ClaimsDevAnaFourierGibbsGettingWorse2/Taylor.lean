import Arche.Lessons.FourierPointwise.Gibbs

open Arche.Lessons.FourierPointwise.Gibbs
namespace Arche.Lessons.Astra.ClaimsDevAnaFourierGibbsGettingWorse2.Taylor

set_option maxHeartbeats 1200000 in
theorem bounds (u : ℝ) (hu : 0 ≤ u) :
    u - u^3/6 + u^5/120 - u^7/5040 + u^9/362880 - u^11/39916800 + u^13/6227020800 - u^15/1307674368000 ≤ Real.sin u ∧
    Real.sin u ≤ u - u^3/6 + u^5/120 - u^7/5040 + u^9/362880 - u^11/39916800 + u^13/6227020800 := by
  have p (n : ℕ) (x : ℝ) := hasDerivAt_pow n x
  have d7 (x : ℝ) (hx : 0 ≤ x) := sub_nonneg.mpr (sine_lower hx)
  have d8 := climb
    (f := fun x => 1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320 - Real.cos x)
    (f' := fun x => Real.sin x - (x - x^3/6 + x^5/120 - x^7/5040))
    (fun x => HasDerivAt.congr_deriv
      (((((((p 2 x).div_const 2).const_sub 1).add ((p 4 x).div_const 24)).sub ((p 6 x).div_const 720)).add ((p 8 x).div_const 40320)).sub (Real.hasDerivAt_cos x))
      (by norm_num; ring))
    (by simp) d7
  have d9 := climb
    (f := fun x => x - x^3/6 + x^5/120 - x^7/5040 + x^9/362880 - Real.sin x)
    (f' := fun x => 1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320 - Real.cos x)
    (fun x => HasDerivAt.congr_deriv
      ((((((hasDerivAt_id x).sub ((p 3 x).div_const 6)).add ((p 5 x).div_const 120)).sub ((p 7 x).div_const 5040)).add ((p 9 x).div_const 362880)).sub (Real.hasDerivAt_sin x))
      (by norm_num; ring))
    (by simp) d8
  have d10 := climb
    (f := fun x => Real.cos x - (1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320 - x^10/3628800))
    (f' := fun x => x - x^3/6 + x^5/120 - x^7/5040 + x^9/362880 - Real.sin x)
    (fun x => HasDerivAt.congr_deriv
      ((Real.hasDerivAt_cos x).sub (((((((p 2 x).div_const 2).const_sub 1).add ((p 4 x).div_const 24)).sub ((p 6 x).div_const 720)).add ((p 8 x).div_const 40320)).sub ((p 10 x).div_const 3628800)))
      (by norm_num; ring))
    (by simp) d9
  have d11 := climb
    (f := fun x => Real.sin x - (x - x^3/6 + x^5/120 - x^7/5040 + x^9/362880 - x^11/39916800))
    (f' := fun x => Real.cos x - (1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320 - x^10/3628800))
    (fun x => HasDerivAt.congr_deriv
      ((Real.hasDerivAt_sin x).sub ((((((hasDerivAt_id x).sub ((p 3 x).div_const 6)).add ((p 5 x).div_const 120)).sub ((p 7 x).div_const 5040)).add ((p 9 x).div_const 362880)).sub ((p 11 x).div_const 39916800)))
      (by norm_num; ring))
    (by simp) d10
  have d12 := climb
    (f := fun x => 1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320 - x^10/3628800 + x^12/479001600 - Real.cos x)
    (f' := fun x => Real.sin x - (x - x^3/6 + x^5/120 - x^7/5040 + x^9/362880 - x^11/39916800))
    (fun x => HasDerivAt.congr_deriv
      (((((((((p 2 x).div_const 2).const_sub 1).add ((p 4 x).div_const 24)).sub ((p 6 x).div_const 720)).add ((p 8 x).div_const 40320)).sub ((p 10 x).div_const 3628800)).add ((p 12 x).div_const 479001600)).sub (Real.hasDerivAt_cos x))
      (by norm_num; ring))
    (by simp) d11
  have d13 := climb
    (f := fun x => x - x^3/6 + x^5/120 - x^7/5040 + x^9/362880 - x^11/39916800 + x^13/6227020800 - Real.sin x)
    (f' := fun x => 1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320 - x^10/3628800 + x^12/479001600 - Real.cos x)
    (fun x => HasDerivAt.congr_deriv
      ((((((((hasDerivAt_id x).sub ((p 3 x).div_const 6)).add ((p 5 x).div_const 120)).sub ((p 7 x).div_const 5040)).add ((p 9 x).div_const 362880)).sub ((p 11 x).div_const 39916800)).add ((p 13 x).div_const 6227020800)).sub (Real.hasDerivAt_sin x))
      (by norm_num; ring))
    (by simp) d12
  have d14 := climb
    (f := fun x => Real.cos x - (1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320 - x^10/3628800 + x^12/479001600 - x^14/87178291200))
    (f' := fun x => x - x^3/6 + x^5/120 - x^7/5040 + x^9/362880 - x^11/39916800 + x^13/6227020800 - Real.sin x)
    (fun x => HasDerivAt.congr_deriv
      ((Real.hasDerivAt_cos x).sub (((((((((p 2 x).div_const 2).const_sub 1).add ((p 4 x).div_const 24)).sub ((p 6 x).div_const 720)).add ((p 8 x).div_const 40320)).sub ((p 10 x).div_const 3628800)).add ((p 12 x).div_const 479001600)).sub ((p 14 x).div_const 87178291200)))
      (by norm_num; ring))
    (by simp) d13
  have d15 := climb
    (f := fun x => Real.sin x - (x - x^3/6 + x^5/120 - x^7/5040 + x^9/362880 - x^11/39916800 + x^13/6227020800 - x^15/1307674368000))
    (f' := fun x => Real.cos x - (1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320 - x^10/3628800 + x^12/479001600 - x^14/87178291200))
    (fun x => HasDerivAt.congr_deriv
      ((Real.hasDerivAt_sin x).sub ((((((((hasDerivAt_id x).sub ((p 3 x).div_const 6)).add ((p 5 x).div_const 120)).sub ((p 7 x).div_const 5040)).add ((p 9 x).div_const 362880)).sub ((p 11 x).div_const 39916800)).add ((p 13 x).div_const 6227020800)).sub ((p 15 x).div_const 1307674368000)))
      (by norm_num; ring))
    (by simp) d14
  exact ⟨sub_nonneg.mp (d15 u hu), sub_nonneg.mp (d13 u hu)⟩

end Arche.Lessons.Astra.ClaimsDevAnaFourierGibbsGettingWorse2.Taylor
