import Mathlib

open Complex Filter
namespace Arche.Lessons.Conformal.FalseStrip

noncomputable def f (z : ℂ) := exp (exp z)

/-- ana.conformal.false-strip.witness. Both edges have modulus one,
while the positive real ray gives arbitrarily large interior values. -/
theorem counterexample :
    ContinuousOn f {z | |z.im| ≤ Real.pi / 2} ∧
    DifferentiableOn ℂ f {z | |z.im| < Real.pi / 2} ∧
    (∀ z : ℂ, |z.im| = Real.pi / 2 → ‖f z‖ = 1) ∧
    Tendsto (fun x : ℝ => ‖f x‖) atTop atTop ∧
    (∃ z : ℂ, |z.im| < Real.pi / 2 ∧ 1 < ‖f z‖) := by
  have hd : Differentiable ℂ f := differentiable_id.cexp.cexp
  refine ⟨hd.continuous.continuousOn, hd.differentiableOn, ?_, ?_, ?_⟩
  · intro z hz
    have hc : Real.cos z.im = 0 := by
      rw [← Real.cos_abs, hz, Real.cos_pi_div_two]
    simp [f, norm_exp, exp_re, hc]
  · simpa [f, norm_exp, exp_re, Function.comp_def] using
      Real.tendsto_exp_atTop.comp Real.tendsto_exp_atTop
  · exact ⟨0, by simp [Real.pi_pos], by simp [f, norm_exp]⟩

end Arche.Lessons.Conformal.FalseStrip
