import Arche.Lessons.ComplexAnalysis.Liouville


namespace Arche.Lessons.Astra.ClaimsDevAnaComplexIdentityHalvingEachTime2.Constant

open Arche.Lessons.ComplexAnalysis.Liouville Complex
open scoped Real

theorem certificate :
    (∀ f : ℂ → ℂ, Differentiable ℂ f →
      ((∀ z, ‖f z‖ ≤ 1000) → ∀ z, f z = f 0) ∧
      ((∀ z, 1 ≤ ‖f z‖) → ∀ z, f z = f 0) ∧
      ((∀ z, (f z).re ≤ 3) → ∀ z, f z = f 0)) ∧
    (Differentiable ℂ sin ∧ (∀ x : ℝ, ‖sin x‖ ≤ 1) ∧ sin (π/2) ≠ sin 0) ∧
    (let g := fun z : ℂ => exp (2*π*I*z)
     Differentiable ℂ g ∧ Function.Periodic g 1 ∧ g (1/2) ≠ g 0) := by
  refine ⟨?_, ⟨differentiable_sin, ?_, by simp⟩, ?_⟩
  · intro f hf
    refine ⟨fun h => coefficients hf h, ?_, ?_⟩
    · intro h z
      have hn (w) : f w ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one (h w))
      have hd : Differentiable ℂ (fun w => (f w)⁻¹) := hf.inv hn
      have b (w) : ‖(f w)⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ (h w)
      exact inv_injective (coefficients hd b z)
    · intro h z
      have hd : Differentiable ℂ (fun w => exp (f w)) := hf.cexp
      have b (w) : ‖exp (f w)‖ ≤ Real.exp 3 := by rw [norm_exp]; exact Real.exp_le_exp.mpr (h w)
      have eq : (fun w => exp (f w)) = fun _ => exp (f 0) := funext (coefficients hd b)
      refine is_const_of_deriv_eq_zero hf (fun w => ?_) z 0
      have d := ((hf w).hasDerivAt.cexp).deriv
      rw [eq, deriv_const'] at d
      simpa [exp_ne_zero] using (eq_comm.mp d)
  · intro x
    rw [← ofReal_sin,norm_real,Real.norm_eq_abs]
    exact Real.abs_sin_le_one _
  · intro g
    refine ⟨by unfold g; fun_prop, fun z => ?_, ?_⟩
    · unfold g
      rw [mul_add,mul_one,exp_add,exp_two_pi_mul_I,mul_one]
    · unfold g
      rw [show (2*π*I*(1/2):ℂ) = π*I by ring,exp_pi_mul_I,mul_zero,exp_zero]
      norm_num

end Arche.Lessons.Astra.ClaimsDevAnaComplexIdentityHalvingEachTime2.Constant
