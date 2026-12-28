import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaRatesPushBreathAndHammer1.Resonance
noncomputable section
open Real Filter Topology
open Complex (I)

theorem limit {p : ℝ} (hp : 0 < p) (t : ℝ) :
    (∀ w : ℝ, (cos (w*t) - cos (p*t))/(p^2-w^2) =
      2*sin ((p-w)*t/2)*sin ((p+w)*t/2)/(p^2-w^2)) ∧
    Tendsto (fun w : ℝ => (cos (w*t) - cos (p*t))/(p^2-w^2))
      (𝓝[≠] p) (𝓝 (t*sin (p*t)/(2*p))) := by
  constructor
  · intro w
    have a := cos_sub ((p+w)*t/2) ((p-w)*t/2)
    have b := cos_add ((p+w)*t/2) ((p-w)*t/2)
    rw [show (p+w)*t/2 - (p-w)*t/2 = w*t by ring] at a
    rw [show (p+w)*t/2 + (p-w)*t/2 = p*t by ring] at b
    rw [a,b]; ring
  · have d := hasDerivAt_iff_tendsto_slope.mp (((hasDerivAt_id' p).mul_const t).cos)
    have u : Tendsto (fun w : ℝ => -(p+w)) (𝓝[≠] p) (𝓝 (-(p+p))) :=
      (continuousAt_const.add continuousAt_id).neg.continuousWithinAt
    have h := d.div u (by linarith)
    rw [show -sin (p*t)*(1*t) / -(p+p) = t*sin (p*t)/(2*p) by ring] at h
    apply h.congr'
    filter_upwards with w
    simp only [Pi.div_apply,slope_def_field,div_eq_mul_inv, mul_assoc]
    rw [show p^2-w^2 = (w-p)*(-(p+w)) by ring, mul_inv]

theorem phase {c p : ℝ} (hc : 0 < c) (hp : 0 < p) :
    let R := 1/(2*c*p)
    1/(2*I*c*p) = (R:ℂ) * Complex.exp (-((π:ℂ)/2)*I) ∧
    ∀ t, 0 ≤ cos (p*t) * deriv (fun s => R*sin (p*s)) t := by
  intro R
  constructor
  · rw [neg_mul,Complex.exp_neg,Complex.exp_pi_div_two_mul_I]
    unfold R
    push_cast
    field_simp
  · intro t
    rw [((((hasDerivAt_id' t).const_mul p).sin).const_mul R).deriv]
    have hr : 0 < R := by unfold R; positivity
    nlinarith [mul_nonneg (sq_nonneg (cos (p*t))) (mul_pos hr hp).le]
end
end Arche.Lessons.Astra.ClaimsDevAnaRatesPushBreathAndHammer1.Resonance
