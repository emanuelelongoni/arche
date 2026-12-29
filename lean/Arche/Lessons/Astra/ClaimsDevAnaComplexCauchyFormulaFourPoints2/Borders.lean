import Arche.Lessons.Next.CxPlane.FalseBoundary

open Complex ComplexConjugate Metric Set
open scoped Real
open Arche.Lessons.Next.CxPlane.FalseBoundary

namespace Arche.Lessons.Astra.ClaimsDevAnaComplexCauchyFormulaFourPoints2.Borders

def admits (g : ℂ → ℂ) : Prop := ∃ F, Extends F g

lemma obstruction {g : ℂ → ℂ} {k : ℕ} (e : (∮ w in C(0, 1), g w * w ^ k) ≠ 0) :
    ¬ admits g := by
  rintro ⟨F, h⟩
  exact e (moments h k)

lemma poly : Differentiable ℂ (fun w : ℂ => w^2) := by fun_prop

lemma rat : DifferentiableOn ℂ (fun w : ℂ => 1 / (w - 2)) (ball 0 2) := by
  intro z hz
  have ne : z - 2 ≠ 0 := sub_ne_zero.mpr (fun e => by subst z; norm_num [mem_ball] at hz)
  have d1 : DifferentiableAt ℂ (fun _ : ℂ => (1:ℂ)) z := by fun_prop
  have d2 : DifferentiableAt ℂ (fun w : ℂ => w - 2) z := by fun_prop
  exact (d1.div d2 ne).differentiableWithinAt

lemma conjugate : (∮ w in C(0, 1), (conj w)^2 * w) = 2 * π * I := by
  refine Eq.trans ?_ integral_conj
  refine circleIntegral.integral_congr zero_le_one fun w hw => ?_
  have hw0 : w ≠ 0 := ne_of_mem_sphere hw one_ne_zero
  rw [conj_eq hw, sq, mul_assoc, inv_mul_cancel₀ hw0, mul_one]

lemma realpart : (∮ w in C(0, 1), (w.re : ℂ)) = π * I := by
  let f (z : ℂ) := (z^2 + 1) / 2
  have df : Differentiable ℂ f := by unfold f; fun_prop
  have hz : (0:ℂ) ∈ ball (0:ℂ) 1 := mem_ball_self one_pos
  have eq : EqOn (fun w : ℂ => (w.re : ℂ)) (fun w => (w - 0)⁻¹ • f w) (sphere 0 1) := by
    intro w hw
    have hw0 : w ≠ 0 := ne_of_mem_sphere hw one_ne_zero
    have e := Complex.add_conj w
    rw [conj_eq hw, Complex.ofReal_mul, Complex.ofReal_ofNat] at e
    dsimp only [f]
    rw [smul_eq_mul, sub_zero, show (w.re : ℂ) = (w + w⁻¹) / 2 by rw [e]; ring]
    field_simp
  rw [circleIntegral.integral_congr zero_le_one eq, df.diffContOnCl.circleIntegral_sub_inv_smul hz,
    smul_eq_mul]
  unfold f
  ring

lemma pole : (∮ w in C(0, 1), 1 / (2*w-1)) = π * I := by
  have hz : (1/2 : ℂ) ∈ ball (0:ℂ) 1 := by norm_num [mem_ball, norm_div]
  have eq : (fun w : ℂ => 1 / (2*w-1)) = fun w => (1/2 : ℂ) * (w - 1/2)⁻¹ := by
    funext w
    rw [show 2*w-1 = 2*(w-1/2) by ring, one_div, mul_inv, one_div]
  rw [eq, circleIntegral.integral_const_mul, circleIntegral.integral_sub_inv_of_mem_ball hz]
  ring

theorem which_borders :
    admits (fun w => w^2) ∧
    ¬ admits (fun w => (conj w)^2) ∧
    ¬ admits (fun w => (w.re : ℂ)) ∧
    admits (fun w => 1/(w-2)) ∧
    ¬ admits (fun w => 1/(2*w-1)) ∧
    (∀ g, admits g → ∀ k : ℕ, (∮ w in C(0, 1), g w * w^k) = 0) ∧
    (∮ w in C(0, 1), (conj w)^2 * w) = 2 * π * I ∧
    (∮ w in C(0, 1), (w.re : ℂ)) = π * I ∧
    (∮ w in C(0, 1), 1 / (2*w-1)) = π * I := by
  have hn : (π : ℂ) * I ≠ 0 := by simp [Real.pi_ne_zero]
  refine ⟨⟨_, poly.continuous.continuousOn, poly.differentiableOn, fun _ _ => rfl⟩,
    obstruction (k := 1) ?_, obstruction (k := 0) ?_, ?_, obstruction (k := 0) ?_,
    fun _ h => moments h.choose_spec, conjugate, realpart, pole⟩
  · simp only [pow_one, conjugate]
    simp [Real.pi_ne_zero]
  · simpa only [pow_zero, mul_one, realpart] using hn
  · exact ⟨_, rat.continuousOn.mono (closedBall_subset_ball (by norm_num)),
      rat.mono (ball_subset_ball (by norm_num)), fun _ _ => rfl⟩
  · simpa only [pow_zero, mul_one, pole] using hn

end Arche.Lessons.Astra.ClaimsDevAnaComplexCauchyFormulaFourPoints2.Borders
