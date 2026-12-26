import Mathlib
import Arche.Lessons.Statistics.SteinParadox

set_option autoImplicit false
noncomputable section

namespace Arche.Lessons.Astra.ClaimsDevProbStatisticsSteinParadoxCatBridgeBook1.Scalar

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open Arche.Lessons.Statistics.SteinParadox Arche.Lessons.Statistics.SteinLemma

lemma power (n : ℕ) : Integrable (fun t : ℝ => t^n) (normal 3 1) := by
  have hh : MemLp id (n : ℝ≥0∞) (normal 3 1) := memLp_id_gaussianReal' _ (by simp)
  exact hh.integrable_norm_pow'.mono' (by fun_prop) (.of_forall fun t => by simp)

private lemma recurrence (n : ℕ) :
    (∫ t, t^(n+1) ∂normal 3 1) - 3 * (∫ t, t^n ∂normal 3 1) =
      (n : ℝ) * (∫ t, t^(n-1) ∂normal 3 1) := by
  have hd : deriv (fun t : ℝ => t^n) = fun t => (n : ℝ)*t^(n-1) :=
    funext fun t => (hasDerivAt_pow n t).deriv
  have h := (steinLemma zero_lt_one (gaussian_density zero_lt_one 3) (g := fun t => t^n)
    (by fun_prop) (by rw [hd]; fun_prop) (by rw [hd]; exact (power _).const_mul _)).2
  have e : (fun t : ℝ => (t-3)*t^n) = fun t => t^(n+1)-3*t^n := by
    funext t; ring
  rw [hd, e, integral_sub (power _) ((power _).const_mul _), integral_const_mul,
    integral_const_mul, one_pow, one_mul] at h
  simpa only [normal, one_pow] using h

lemma moments : (∫ t, t ∂normal 3 1) = 3 ∧ (∫ t, t^2 ∂normal 3 1) = 10 ∧
    (∫ t, t^3 ∂normal 3 1) = 36 := by
  have h₁ := recurrence 0
  have h₂ := recurrence 1
  have h₃ := recurrence 2
  norm_num at h₁ h₂ h₃
  exact ⟨integral_id_gaussianReal, by linarith, by linarith⟩

lemma scalar (n : ℕ) {r : ℝ} (hr : 0 < r) :
    (∫ t, (t - 3) * (t / (t^2 + r)) * t^n ∂normal 3 1) =
    ∫ t, ((1 / (t^2+r) - 2*t^2/(t^2+r)^2) * t^n + (n : ℝ)*t^n/(t^2+r)) ∂normal 3 1 := by
  have ne (t : ℝ) : t ^ 2 + r ≠ 0 := by positivity
  let g := fun t : ℝ => t / (t^2+r) * t^n
  let D := fun t : ℝ => (1 / (t^2+r) - 2*t^2/(t^2+r)^2) * t^n + (n : ℝ)*t^n/(t^2+r)
  have hd (t : ℝ) : HasDerivAt g (D t) t := by
    have q := (hasDerivAt_id' t).div ((hasDerivAt_pow 2 t).add_const r) (ne t)
    refine (q.mul (hasDerivAt_pow n t)).congr_deriv ?_
    dsimp [D]
    have := ne t
    cases n <;> simp only [Nat.succ_sub_one, pow_succ, Nat.cast_zero, Nat.cast_succ] <;>
      field_simp; ring
  have hD : deriv g = D := funext fun t => (hd t).deriv
  have hc : Continuous D := by
    unfold D
    fun_prop (disch := intro t; positivity)
  have hi : Integrable D (normal 3 1) := by
    refine ((power n).norm.const_mul ((3+n : ℝ)/r)).mono' hc.aestronglyMeasurable
      (.of_forall fun t => ?_)
    have hq : r ≤ t^2+r := by linarith [sq_nonneg t]
    have qpos := hr.trans_le hq
    unfold D
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_div, norm_mul, Real.norm_of_nonneg qpos.le,
      Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_eq_abs]
    have h₁ := three (sq_nonneg t) (show t^2 ≤ t^2+r by linarith)
    refine (add_le_add_left (mul_le_mul_of_nonneg_right h₁ (norm_nonneg (t^n))) _).trans ?_
    rw [show 3*(1/(t^2+r))*‖t^n‖ + (n : ℝ)*‖t^n‖/(t^2+r) =
      ((3+n : ℝ)/(t^2+r))*‖t^n‖ by ring]
    gcongr
  have h := (steinLemma zero_lt_one (gaussian_density zero_lt_one 3) (g := g)
    (fun t => (hd t).differentiableAt) (hD.symm ▸ hc) (hD.symm ▸ hi)).2
  rw [hD, one_pow, one_mul] at h
  simpa only [normal, one_pow, g, D, mul_assoc] using h

end Arche.Lessons.Astra.ClaimsDevProbStatisticsSteinParadoxCatBridgeBook1.Scalar
