import Arche.Lessons.Astra.ClaimsDevAnaLinearisePartialsFogOnTheMountain1.Sine
import Arche.Developments.FogOnTheMountain.Claim7
import Mathlib.Analysis.Real.Sqrt

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevAnaLinearisePartialsFogOnTheMountain1.Errors

open Arche.Developments.FogOnTheMountain Claim7

noncomputable def E (f : ℝ × ℝ → ℝ) (p q h k : ℝ) :=
  (f (h,k) - h*p - k*q) / Real.sqrt (h^2+k^2)

noncomputable def hill (z : ℝ × ℝ) := z.1/2 + z.2/4 + z.1*z.2

theorem certificate :
    Sine.Result ∧
    (ground (0,0) = 0 ∧ HasPartialX ground 0 0 0 ∧ HasPartialY ground 0 0 0) ∧
    (cone (0,0) = 0 ∧ HasPartialX cone 0 0 1 ∧ HasPartialY cone 0 0 0) ∧
    (hill (0,0) = 0 ∧ HasPartialX hill 0 0 (1/2) ∧ HasPartialY hill 0 0 (1/4)) ∧
    (∀ h k t : ℝ, (h,k) ≠ (0,0) → 0 < t →
      E ground 0 0 (t*h) (t*k) = E ground 0 0 h k / t ∧
      E cone 1 0 (t*h) (t*k) = E cone 1 0 h k ∧
      E hill (1/2) (1/4) (t*h) (t*k) = t * E hill (1/2) (1/4) h k) ∧
    ¬ DifferentiableAt ℝ cone (0,0) ∧ DifferentiableAt ℝ hill (0,0) := by
  refine ⟨Sine.certificate, ⟨by simp [ground_eq], ground_tent⟩,
    ⟨by simp [cone_eq], Claim7.certificate.{0,0}.2.2.1⟩,
    ⟨by simp [hill], ?_, ?_⟩, ?_, Claim7.certificate.{0,0}.2.2.2.2.2, ?_⟩
  · rw [hasPartialX_iff]
    simpa [hill] using (hasDerivAt_id' (0:ℝ)).div_const 2
  · rw [hasPartialY_iff]
    simpa [hill] using (hasDerivAt_id' (0:ℝ)).div_const 4
  · intro h k t hn ht
    have nd := denominator hn
    have ns : Real.sqrt (h^2+k^2) ≠ 0 := (Real.sqrt_pos.mpr
      (lt_of_le_of_ne (by positivity) nd.symm)).ne'
    have sm : cone (t*h,t*k) = t * cone (h,k) := cone_smul t (h,k)
    simp only [E, ground_eq, sm, hill,
      show (t*h)^2+(t*k)^2 = t^2*(h^2+k^2) by ring,
      Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le]
    constructor
    · field_simp; ring
    constructor <;> field_simp <;> ring
  · unfold hill
    fun_prop

end Arche.Lessons.Astra.ClaimsDevAnaLinearisePartialsFogOnTheMountain1.Errors
