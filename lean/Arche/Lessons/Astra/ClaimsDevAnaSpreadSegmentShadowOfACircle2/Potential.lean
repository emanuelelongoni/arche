import Mathlib
open Real MeasureTheory Set

namespace Arche.Lessons.Astra.ClaimsDevAnaSpreadSegmentShadowOfACircle2.Potential
noncomputable section

def circle (x : ℂ) := circleAverage (fun y => log (1 / ‖x-y‖)) 0 1

private lemma mean (x : ℂ) :
    circle x = -circleAverage (fun y => log ‖y-x‖) 0 1 := by
  simp only [circle, circleAverage, one_div, Real.log_inv, norm_sub_rev x,
    intervalIntegral.integral_neg, smul_neg]

theorem circlePotential :
    (∀ x : ℂ, ‖x‖ < 1 → circle x = 0) ∧
    (∀ x : ℂ, 1 < ‖x‖ → circle x = -log ‖x‖) ∧
    (∀ x : ℂ, ‖x‖ = 0 → exp (circle x) = 1) ∧
    (∀ x : ℂ, ‖x‖ = 1/2 → exp (circle x) = 1) ∧
    (∀ x : ℂ, ‖x‖ = 3 → exp (circle x) = 1/3) := by
  have inside (x : ℂ) (h : ‖x‖ < 1) : circle x = 0 := by
    rw [mean, circleAverage_log_norm_sub_const₀ h, neg_zero]
  have outside (x : ℂ) (h : 1 < ‖x‖) : circle x = -log ‖x‖ := by
    rw [mean, circleAverage_log_norm_sub_const₂ h]
  refine ⟨inside,outside,?_,?_,?_⟩
  · intro x h; rw [inside x (by linarith), exp_zero]
  · intro x h; rw [inside x (by linarith), exp_zero]
  · intro x h; rw [outside x (by linarith), h, exp_neg, exp_log (by norm_num), one_div]

def segment (x : ℝ) := (∫ y in (-1:ℝ)..1, log (1 / |x-y|)) / 2

private lemma formula (x : ℝ) :
    segment x = -((x+1)*log (x+1) - (x-1)*log (x-1) - (x+1) + (x-1)) / 2 := by
  simp only [segment,one_div,Real.log_inv,Real.log_abs,intervalIntegral.integral_neg]
  rw [intervalIntegral.integral_comp_sub_left log, integral_log, sub_neg_eq_add]

theorem evenlySpread :
    segment 0 = 1 ∧ segment (-1) = 1 - log 2 ∧ segment 1 = 1 - log 2 ∧
    ¬ ∃ c : ℝ, ∀ x ∈ Icc (-1:ℝ) 1, segment x = c := by
  have h0 : segment 0 = 1 := by norm_num [formula, Real.log_neg_eq_log]
  have hn : segment (-1) = 1 - log 2 := by
    norm_num [formula, Real.log_neg_eq_log]
    ring
  have hp : segment 1 = 1 - log 2 := by
    norm_num [formula]
    ring
  refine ⟨h0,hn,hp,?_⟩
  rintro ⟨c,h⟩
  linarith [h 0 (by constructor <;> norm_num), h 1 (by constructor <;> norm_num),
    log_pos (show (1:ℝ) < 2 by norm_num)]

end
end Arche.Lessons.Astra.ClaimsDevAnaSpreadSegmentShadowOfACircle2.Potential
