import Mathlib

open MeasureTheory Complex Filter Topology Set
open scoped Real

namespace Arche.Lessons.Asymptotics.StationaryPhase
noncomputable section

def gaussian (a : ℂ) := ∫ t : ℝ, exp (-a * (t : ℂ)^2)

lemma analyticGaussian : AnalyticOnNhd ℂ gaussian {a : ℂ | 0 < a.re} := by
  apply DifferentiableOn.analyticOnNhd _ (isOpen_lt continuous_const continuous_re)
  intro a ha
  obtain ⟨d, hd, hda⟩ := exists_between (show 0 < a.re from ha)
  have hi : Integrable (fun t : ℝ => t^2 * Real.exp (-d*t^2)) := by
    simpa using integrable_rpow_mul_exp_neg_mul_sq hd (by norm_num : (-1:ℝ) < 2)
  have hs : {z : ℂ | d < z.re} ∈ 𝓝 a :=
    (isOpen_lt continuous_const continuous_re).mem_nhds hda

  unfold gaussian
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z (t : ℝ) => exp (-z * (t : ℂ)^2))
    (F' := fun z (t : ℝ) => exp (-z * (t : ℂ)^2) * (-(t : ℂ)^2))
    hs (Eventually.of_forall fun z => Continuous.aestronglyMeasurable (by fun_prop))
    (integrable_cexp_neg_mul_sq ha) (Continuous.aestronglyMeasurable (by fun_prop))
    ?_ hi ?_).2.differentiableAt.differentiableWithinAt
  · filter_upwards with t
    intro z hz
    rw [norm_mul, norm_neg, norm_pow, norm_real, Real.norm_eq_abs, sq_abs,
      norm_cexp_neg_mul_sq, mul_comm]
    gcongr

  · filter_upwards with t
    intro z _
    simpa using (((hasDerivAt_id' z).neg.mul_const ((t : ℂ)^2)).cexp)

/-- ana.asymptotics.stationary-phase.proof, step 3. Continue the real Gaussian
integral from the positive axis using the identity theorem. -/
theorem complexGaussian {a : ℂ} (ha : 0 < a.re) :
    gaussian a = ((π : ℂ) / a) ^ (1 / 2 : ℂ) := by
  have hr : AnalyticOnNhd ℂ (fun z : ℂ => ((π : ℂ) / z) ^ (1 / 2 : ℂ))
      {z : ℂ | 0 < z.re} := by
    apply DifferentiableOn.analyticOnNhd _ (isOpen_lt continuous_const continuous_re)
    intro z hz
    change 0 < z.re at hz
    have hn : z ≠ 0 := by intro h; simp [h] at hz
    apply DifferentiableAt.differentiableWithinAt
    apply ((differentiableAt_const (π:ℂ)).div differentiableAt_id hn).cpow_const
    change (π:ℂ) / z ∈ slitPlane
    left
    rw [div_re, ofReal_im, ofReal_re, zero_mul, zero_div, add_zero]
    exact div_pos (mul_pos Real.pi_pos hz) (normSq_pos.mpr hn)
  refine analyticGaussian.eqOn_of_preconnected_of_frequently_eq hr
    (convex_halfSpace_re_gt 0).isPreconnected (show (1:ℂ) ∈ {z : ℂ | 0 < z.re} by simp)
    ?_ ha
  have ht : Tendsto ofReal (𝓝[>] (1:ℝ)) (𝓝[≠] (1:ℂ)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · simpa using (continuous_ofReal.tendsto (1:ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Ioi 1))
    · filter_upwards [self_mem_nhdsWithin] with x hx
      simpa using (ne_of_gt (show 1 < x from hx))
  apply ht.frequently
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin] with x hx
  have xp : 0 < x := lt_trans zero_lt_one hx
  have he : gaussian x = ↑(∫ t : ℝ, Real.exp (-x*t^2)) := by
    unfold gaussian
    rw [← integral_complex_ofReal]
    simp
  rw [he, integral_gaussian, Real.sqrt_eq_rpow, ofReal_cpow (by positivity)]
  push_cast
  rfl

end
end Arche.Lessons.Asymptotics.StationaryPhase

