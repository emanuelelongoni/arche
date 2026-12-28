import Mathlib

open Complex Metric Real
namespace Arche.Lessons.Astra.ClaimsDevAnaComplexCauchyFormulaFourPoints2.Circles

private lemma inside {f : ℂ → ℂ} (hf : Differentiable ℂ f) {z : ℂ} (hz : ‖z‖ < 2) :
    (2 * π * I : ℂ)⁻¹ * (∮ w in C(0, 2), f w / (w - z)) = f z := by
  have m : z ∈ ball (0 : ℂ) 2 := by simpa [mem_ball] using hz
  simpa only [smul_eq_mul, div_eq_mul_inv, mul_comm (f _) _] using
    hf.diffContOnCl.two_pi_i_inv_smul_circleIntegral_sub_inv_smul m

theorem inside_or_outside :
    (2 * π * I : ℂ)⁻¹ * (∮ w in C(0, 2), w^2 / (w - 1)) = 1 ∧
    (2 * π * I : ℂ)⁻¹ * (∮ w in C(0, 2), w^2 / (w - 3)) = 0 ∧
    (2 * π * I : ℂ)⁻¹ * (∮ w in C(0, 2), Complex.exp w / w) = 1 ∧
    DifferentiableOn ℂ (fun w : ℂ => w^2 / (w - 3)) (ball 0 3) := by
  have d : DifferentiableOn ℂ (fun w : ℂ => w^2 / (w - 3)) (ball 0 3) := by
    intro z hz
    have ne : z - 3 ≠ 0 := sub_ne_zero.mpr (fun e => by subst z; norm_num [mem_ball] at hz)
    have d1 : DifferentiableAt ℂ (fun w : ℂ => w^2) z := by fun_prop
    have d2 : DifferentiableAt ℂ (fun w : ℂ => w - 3) z := by fun_prop
    exact (d1.div d2 ne).differentiableWithinAt
  have hc : DiffContOnCl ℂ (fun w : ℂ => w^2 / (w - 3)) (ball 0 2) :=
    (d.mono (closure_ball_subset_closedBall.trans (closedBall_subset_ball (by norm_num)))).diffContOnCl
  refine ⟨?_, ?_, ?_, d⟩
  · simpa using inside (differentiable_pow 2) (z := 1) (by norm_num)
  · rw [hc.circleIntegral_eq_zero (by norm_num), mul_zero]
  · simpa using inside Complex.differentiable_exp (z := 0) (by norm_num)

theorem two_averages :
    circleAverage Complex.exp 0 5 = 1 ∧
    circleAverage (fun w : ℂ => w^2 + 3) 1 2 = 4 ∧
    Differentiable ℂ Complex.exp ∧ Differentiable ℂ (fun w : ℂ => w^2 + 3) := by
  have f : Differentiable ℂ Complex.exp := Complex.differentiable_exp
  have g : Differentiable ℂ (fun w : ℂ => w^2 + 3) := by fun_prop
  refine ⟨?_, ?_, f, g⟩
  · rw [f.diffContOnCl.circleAverage, Complex.exp_zero]
  · rw [g.diffContOnCl.circleAverage]
    norm_num

end Arche.Lessons.Astra.ClaimsDevAnaComplexCauchyFormulaFourPoints2.Circles
