import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaGridWavesBackwardWheel1.Heat
open MeasureTheory Set Real
noncomputable section

open Complex

def u (j x t : ℝ) : ℂ :=
  Complex.exp (-((j:ℂ)^2)*t) * Complex.exp (I*j*x)

theorem certificate (j x t : ℝ) :
    HasDerivAt (u j x) (-((j:ℂ)^2) * u j x t) t ∧
    HasDerivAt (fun y => deriv (fun z => u j z t) y) (-((j:ℂ)^2) * u j x t) x := by
  have dx (y : ℝ) : HasDerivAt (fun z => u j z t) (I*j*u j y t) y := by
    unfold u
    convert (((Complex.ofRealCLM.hasDerivAt (x := y)).const_mul (I*j)).cexp.const_mul
      (Complex.exp (-((j:ℂ)^2)*t))) using 1
    all_goals simp [show ∀ v : ℝ, ofRealCLM v = (v : ℂ) from fun _ => rfl]
    all_goals ring
  constructor
  · unfold u
    convert (((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-((j:ℂ)^2))).cexp.mul_const
      (Complex.exp (I*j*x))) using 1
    all_goals simp [show ∀ v : ℝ, ofRealCLM v = (v : ℂ) from fun _ => rfl]
    all_goals ring
  · simp_rw [fun y => (dx y).deriv]
    convert (dx x).const_mul (I*j) using 1
    linear_combination - (j:ℂ)^2 * u j x t * Complex.I_sq

end
end Arche.Lessons.Astra.ClaimsDevAnaGridWavesBackwardWheel1.Heat
