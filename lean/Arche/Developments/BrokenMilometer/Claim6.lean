import Arche.Developments.BrokenMilometer.Basic

set_option autoImplicit false

namespace Arche.Developments.BrokenMilometer.Claim6

open Set
open Arche.Lessons.RiemannIntegral Arche.Lessons.RiemannIntegral.Defs
open Arche.Developments.BrokenMilometer.Basic

/-!
Certificate for the claim `m6` of `dev.ana.integral.fundamental-one.broken-milometer`, stated
in the section "From the slope back to the way" (two areas).
-/

/-- The claim `m6`. -/
theorem certificate :
    -- `x³/3` has the slope `x²`, and the area is `1/3`
    ((∀ x : ℝ, HasDerivAt (fun x : ℝ => x ^ 3 / 3) (x ^ 2) x) ∧
      Integrable (fun x => x ^ 2) 0 1 ∧ integral (fun x => x ^ 2) 0 1 = 1 / 3) ∧
    -- `-cos x` has the slope `sin x`, and the area under one arch of the sine is 2
    ((∀ x : ℝ, HasDerivAt (fun x : ℝ => -Real.cos x) (Real.sin x) x) ∧
      Integrable Real.sin 0 Real.pi ∧ integral Real.sin 0 Real.pi = 2) := by
  have A : ∀ x : ℝ, HasDerivAt (fun x : ℝ => x ^ 3 / 3) (x ^ 2) x := fun x => by
    have := (hasDerivAt_pow 3 x).div_const 3
    convert this using 1
    push_cast
    ring
  have B : ∀ x : ℝ, HasDerivAt (fun x : ℝ => -Real.cos x) (Real.sin x) x := fun x => by
    simpa using (Real.hasDerivAt_cos x).fun_neg
  have I : Integrable (fun x : ℝ => x ^ 2) 0 1 :=
    Classes.continuous one_pos (continuous_pow 2).continuousOn
  have J : Integrable Real.sin 0 Real.pi :=
    Classes.continuous Real.pi_pos Real.continuous_sin.continuousOn
  refine ⟨⟨A, I, ?_⟩, B, J, ?_⟩
  · rw [Fundamental.second I _ fun t _ => (A t).hasDerivWithinAt]
    norm_num
  · rw [Fundamental.second J _ fun t _ => (B t).hasDerivWithinAt]
    norm_num

end Arche.Developments.BrokenMilometer.Claim6
