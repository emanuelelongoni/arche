import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaFluxWorkRoundTheLake2.Turns

open Real
noncomputable section

/-- Dot product of (-y,x)/(x²+y²) and the velocity in Cartesian coordinates. -/
def rate (x y : ℝ → ℝ) (t : ℝ) : ℝ :=
  (-y t * deriv x t + x t * deriv y t) / (x t ^ 2 + y t ^ 2)

/-- A closed walk through the punctured plane, with work in units of 2π. -/
def Answer (x y : ℝ → ℝ) (n : ℝ) : Prop :=
  x (2*π) = x 0 ∧ y (2*π) = y 0 ∧
  (∀ t, 0 < x t ^ 2 + y t ^ 2) ∧
  (∫ t in (0:ℝ)..2*π, rate x y t) = n * (2*π)

private lemma centered (R k : ℝ) (hr : 0 < R)
    (hc : cos (k*(2*π)) = 1) (hs : sin (k*(2*π)) = 0) :
    Answer (fun t => R*cos (k*t)) (fun t => R*sin (k*t)) k := by
  have den (t : ℝ) : (R*cos (k*t))^2 + (R*sin (k*t))^2 = R^2 := by
    rw [mul_pow, mul_pow, ← mul_add, cos_sq_add_sin_sq, mul_one]
  refine ⟨by simp [hc], by simp [hs], fun t => by rw [den]; positivity, ?_⟩
  have e : rate (fun t => R*cos (k*t)) (fun t => R*sin (k*t)) = fun _ => k := by
    funext t
    have d : HasDerivAt (fun x : ℝ => k*x) k t := by
      simpa using (hasDerivAt_id t).const_mul k
    rw [rate, (d.cos.const_mul R).deriv, (d.sin.const_mul R).deriv, den,
      div_eq_iff (by positivity)]
    linear_combination k * den t
  rw [e, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]

private lemma shifted : Answer (fun t => 3 + cos t) sin 0 := by
  have hx (t : ℝ) : 0 < 3 + cos t := by linarith [neg_one_le_cos t]
  have den (t : ℝ) : 0 < (3 + cos t)^2 + sin t^2 := by
    have := hx t
    positivity
  refine ⟨by simp, by simp, den, ?_⟩
  let g := fun t => arctan (sin t / (3 + cos t))
  have dg (t : ℝ) : HasDerivAt g (rate (fun s => 3 + cos s) sin t) t := by
    have d := (hasDerivAt_cos t).const_add 3
    rw [rate, d.deriv, (hasDerivAt_sin t).deriv]
    convert ((hasDerivAt_sin t).div d (hx t).ne').arctan using 1
    have hp := hx t
    have hd := den t
    simp only [Pi.div_apply]
    field_simp
    ring
  have ct : Continuous (rate (fun s => 3 + cos s) sin) := by
    unfold rate
    have dx : deriv (fun s => 3 + cos s) = fun t => -sin t :=
      funext fun t => ((hasDerivAt_cos t).const_add 3).deriv
    rw [dx, Real.deriv_sin]
    have hn : Continuous (fun t => -sin t * -sin t + (3 + cos t) * cos t) := by fun_prop
    have hd : Continuous (fun t => (3 + cos t)^2 + sin t^2) := by fun_prop
    exact hn.div hd (fun t => (den t).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => dg t)
    (ct.intervalIntegrable _ _)]
  simp [g]

theorem turns :
    Answer (fun t => 5*cos t) (fun t => 5*sin t) 1 ∧
    Answer (fun t => 3 + cos t) sin 0 ∧
    Answer (fun t => cos (-2*t)) (fun t => sin (-2*t)) (-2) := by
  refine ⟨?_, shifted, ?_⟩
  · simpa using centered 5 1 (by norm_num) (by simp) (by simp)
  · simpa using centered 1 (-2) (by norm_num)
      (by rw [neg_mul, cos_neg, cos_two_mul]; norm_num)
      (by rw [neg_mul, sin_neg, sin_two_mul]; simp)

end
end Arche.Lessons.Astra.ClaimsDevAnaFluxWorkRoundTheLake2.Turns
