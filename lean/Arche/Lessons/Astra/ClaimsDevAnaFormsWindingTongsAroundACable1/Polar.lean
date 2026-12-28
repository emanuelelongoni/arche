import Mathlib
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaFormsWindingTongsAroundACable1.Polar
open Real Set
set_option maxHeartbeats 800000

def X (r θ : ℝ → ℝ) (t : ℝ) := r t * cos (2*π*θ t)
def Y (r θ : ℝ → ℝ) (t : ℝ) := r t * sin (2*π*θ t)
def work (I a b : ℝ) (x y : ℝ → ℝ) :=
  ∫ t in a..b, I * (x t * deriv y t - y t * deriv x t) / (2*π*(x t^2 + y t^2))

lemma along (I a b : ℝ) (r θ : ℝ → ℝ)
    (hr : ∀ t ∈ uIcc a b, ContDiffAt ℝ 1 r t)
    (ht : ∀ t ∈ uIcc a b, ContDiffAt ℝ 1 θ t)
    (pos : ∀ t ∈ uIcc a b, 0 < r t) :
    work I a b (X r θ) (Y r θ) = I * (θ b - θ a) := by
  have he (t : ℝ) (h : t ∈ uIcc a b) :
      I * (X r θ t * deriv (Y r θ) t - Y r θ t * deriv (X r θ) t) /
        (2*π*(X r θ t^2 + Y r θ t^2)) = I * deriv θ t := by
    have d := ((ht t h).differentiableAt (by simp)).hasDerivAt.const_mul (2*π)
    have e := ((hr t h).differentiableAt (by simp)).hasDerivAt
    unfold X Y
    erw [(e.mul d.sin).deriv, (e.mul d.cos).deriv]
    rw [show (r t * cos (2*π*θ t))^2 + (r t * sin (2*π*θ t))^2 = r t ^ 2 by
      rw [mul_pow, mul_pow, ← mul_add, cos_sq_add_sin_sq, mul_one]]
    have := pos t h
    apply (div_eq_iff (by positivity)).mpr
    linear_combination 2*π*I*r t^2*deriv θ t * sin_sq_add_cos_sq (2*π*θ t)
  have hc : ContinuousOn (deriv θ) (uIcc a b) := by
    intro t h
    exact (((ht t h).fderiv_right (m := 0) (by simp)).continuousAt.clm_apply
      (continuousAt_const (y := (1:ℝ)))).continuousWithinAt
  unfold work
  rw [intervalIntegral.integral_congr he, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t h => ((ht t h).differentiableAt (by simp)).hasDerivAt) (hc.intervalIntegrable)]

theorem certificate (I : ℝ) :
    (∀ a b r θ, (∀ t ∈ uIcc a b, ContDiffAt ℝ 1 r t) →
      (∀ t ∈ uIcc a b, ContDiffAt ℝ 1 θ t) →
      (∀ t ∈ uIcc a b, 0 < r t) →
      work I a b (X r θ) (Y r θ) = I * (θ b - θ a)) ∧
    (∀ R : ℝ, 0 < R →
      (∀ x y : ℝ, x^2+y^2 = R^2 →
        √((I/(2*π*R^2)*(-y))^2 + (I/(2*π*R^2)*x)^2) = |I|/(2*π*R)) ∧
      work I 0 1 (X (fun _ => R) id) (Y (fun _ => R) id) = I) := by
  refine ⟨along I, fun R hR => ⟨?_,?_⟩⟩
  · intro x y h
    rw [mul_pow, mul_pow, ← mul_add, neg_sq, add_comm (y^2), h, sqrt_mul (sq_nonneg _),
      sqrt_sq_eq_abs, abs_div, abs_of_pos (show 0 < 2*π*R^2 by positivity), sqrt_sq hR.le]
    field_simp
  · simpa using along I 0 1 (fun _ => R) id (fun _ _ => contDiffAt_const)
      (fun _ _ => contDiffAt_id) (fun _ _ => hR)
end Arche.Lessons.Astra.ClaimsDevAnaFormsWindingTongsAroundACable1.Polar
