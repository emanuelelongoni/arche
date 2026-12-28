import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.HiddenSix.Claim6

/-!
Certificate for the claim `m6` of `dev.ring.content.descend.hidden-six`, stated in the section
"What this says about factors".
-/

open Polynomial

/-- If `f` has integer coefficients and leading coefficient `1`, every rational root of `f` is an
integer and divides `f(0)`, which is the constant coefficient. -/
theorem certificate (f : ℤ[X]) (hf : f.leadingCoeff = 1) (r : ℚ)
    (hr : (f.map (algebraMap ℤ ℚ)).eval r = 0) :
    ∃ z : ℤ, r = z ∧ z ∣ f.eval 0 ∧ f.eval 0 = f.coeff 0 := by
  have hr' : aeval r f = 0 := by rwa [aeval_def, ← eval_map]
  obtain ⟨z, rfl⟩ := isInteger_of_is_root_of_monic hf hr'
  have hz : f.eval z = 0 := by
    rw [eval_map_algebraMap, aeval_algebraMap_apply] at hr
    exact (FaithfulSMul.algebraMap_injective ℤ ℚ) (by simpa using hr)
  refine ⟨z, rfl, ?_, (coeff_zero_eq_eval_zero f).symm⟩
  have h := sub_dvd_eval_sub z 0 f
  rwa [hz, sub_zero, zero_sub, dvd_neg] at h

end Arche.Developments.HiddenSix.Claim6
