import Arche.Lessons.Next.CxPlane.FalseAxes
import Arche.Developments.SquareEveryPoint.Claim2
import Mathlib.Analysis.Calculus.Deriv.ZPow

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevAnaComplexCauchyRiemannSquareEveryPoint1.Steps

open Complex ComplexConjugate
open Arche.Developments.SquareEveryPoint.Claim2
open Arche.Lessons.Next.CxPlane.FalseAxes

lemma rewrite_f : f = fun w : ℂ => w^3 * (conj w)^(-2:ℤ) := by
  funext w
  by_cases hw : w = 0
  · simp [hw, f_zero]
  have hc : conj w ≠ 0 := by simpa
  have e : (‖w‖ : ℂ)^2 = w * conj w := by rw [mul_conj, normSq_eq_norm_sq, ofReal_pow]
  rw [f_of_ne hw, show (‖w‖ : ℂ)^4 = (w * conj w)^2 by rw [← e]; ring]
  norm_num
  field_simp

lemma away (z : ℂ) (hz : z ≠ 0) :
    HasFDerivAt f (parts (3*z^2/(conj z)^2) (-2*z^3/(conj z)^3)) z ∧
    ‖-2*z^3/(conj z)^3‖ = 2 := by
  have hc : conj z ≠ 0 := by simpa
  constructor
  · rw [rewrite_f]
    have h := (hasDerivAt_zpow (-2) (conj z) (Or.inl hc)).complexToReal_fderiv.comp z (conj_step z)
    convert (hasDerivAt_pow 3 z).complexToReal_fderiv.fun_mul h using 1
    · rfl
    apply ext_one_I <;> norm_num [Function.comp_def] <;> field_simp <;> ring
  · rw [norm_div, norm_mul, norm_neg, norm_pow, norm_pow, norm_conj, norm_ofNat]
    field_simp

theorem certificate :
    (∀ z : ℂ, z ≠ 0 →
      HasFDerivAt f (parts (3*z^2/(conj z)^2) (-2*z^3/(conj z)^3)) z ∧
      ‖-2*z^3/(conj z)^3‖ = 2) ∧
    ¬DifferentiableAt ℝ f 0 ∧ (∀ z : ℂ, ¬DifferentiableAt ℂ f z) ∧
    ∀ z : ℂ, HasFDerivAt (fun w : ℂ => w^2 * conj w)
      (parts (2 * (‖z‖ : ℂ)^2) (z^2)) z := by
  refine ⟨away, fun h => not_differentiable (enough h partials_f rfl neg_zero.symm), ?_, ?_⟩
  · intro z h
    by_cases hz : z = 0
    · exact not_differentiable (hz ▸ h)
    obtain ⟨d, b⟩ := away z hz
    rw [(second_arrow d).1.mp h, norm_zero] at b
    norm_num at b
  · intro z
    have e := sq_conj_step z
    rw [mul_assoc, mul_conj, normSq_eq_norm_sq, ofReal_pow] at e
    exact e

end Arche.Lessons.Astra.ClaimsDevAnaComplexCauchyRiemannSquareEveryPoint1.Steps
