import Mathlib
open Set Real MeasureTheory
open Filter
open scoped Topology

namespace Arche.Lessons.Astra.ClaimsDevAnaLaplaceUniquePriceOfPromises1.Swing
noncomputable section

private lemma sine {p : ℝ} (hp : 0 < p) (k : ℝ) :
    IntegrableOn (fun t => exp (-p*t)*sin (k*t)) (Ioi (0:ℝ)) ∧
    (∫ t in Ioi (0:ℝ), exp (-p*t)*sin (k*t)) = k/(p^2+k^2) := by
  let a : ℂ := ⟨-p,k⟩
  have ha : a.re < 0 := neg_neg_of_pos hp
  have hi := integrableOn_exp_mul_complex_Ioi ha 0
  have h := integral_im hi
  rw [integral_exp_mul_complex_Ioi ha] at h
  constructor
  · simpa [IntegrableOn, RCLike.im_to_complex, Complex.exp_im, a] using hi.im
  · simpa [RCLike.im_to_complex, Complex.exp_im, a, Complex.div_im, Complex.normSq_apply, sq, neg_div]
      using h

theorem streams :
    (∀ p k : ℝ, 0 < p → 0 < k →
      (∫ t in Ioi (0:ℝ), exp (-p*t)*sin (k*t)) = k/(p^2+k^2) ∧ k/(p^2+k^2) < 1/k) ∧
    1000 / (730*π) < 0.44 := by
  constructor
  · intro p k hp hk
    refine ⟨(sine hp k).2, ?_⟩
    field_simp
    nlinarith [sq_pos_of_pos hp]
  · field_simp
    linarith [pi_gt_d2]

private lemma moment {p : ℝ} (hp : 0 < p) :
    IntegrableOn (fun t : ℝ => t * (exp (-p*t) * cos t)) (Ioi 0) ∧
    (∫ t in Ioi (0:ℝ), t * (exp (-p*t) * cos t)) = (p^2-1)/(p^2+1)^2 := by
  let a : ℂ := ⟨-p,1⟩
  have ha : a.re < 0 := neg_neg_of_pos hp
  have hn : a ≠ 0 := fun h => by simpa [h] using ha
  let g (t : ℝ) := Complex.exp (a*t)
  let f (t : ℝ) := (t:ℂ) * g t
  have he (t : ℝ) (ht : 0 ≤ t) : ‖f t‖ = t * exp (-p*t) := by
    simp [f, g, a, Complex.norm_exp, abs_of_nonneg ht]
  have hi : IntegrableOn f (Ioi 0) := by
    have hs : IntegrableOn (fun t : ℝ => t*exp (-p*t)) (Ioi 0) := by
      simpa using integrableOn_rpow_mul_exp_neg_mul_rpow
        (show (-1:ℝ) < 1 by norm_num) zero_lt_one hp
    refine hs.mono' (by unfold f g; fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx using (he x hx.le).le
  have ht : Tendsto f atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h : Tendsto (fun t : ℝ => t*exp (-p*t)) atTop (𝓝 0) := by
      simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 p hp
    exact h.congr' (by filter_upwards [eventually_ge_atTop 0] with t h using (he t h).symm)
  have hd (t : ℝ) (_ : t ∈ Ici (0:ℝ)) : HasDerivAt f (g t + a * f t) t := by
    have d := (hasDerivAt_id' t).ofReal_comp
    convert d.mul (d.const_mul a).cexp using 1
    simp [g,f]
    ring
  have hg : IntegrableOn g (Ioi 0) := integrableOn_exp_mul_complex_Ioi ha _
  have hm := integral_Ioi_of_hasDerivAt_of_tendsto' (f' := fun t => g t + a*f t) hd
    (hg.add (hi.const_mul a)) ht
  rw [integral_add hg (hi.const_mul a), integral_const_mul,
    show (∫ t in Ioi (0:ℝ), g t) = -1/a by
      simpa [g] using integral_exp_mul_complex_Ioi ha 0, show f 0 = 0 by simp [f]] at hm
  have eq : (∫ t in Ioi (0:ℝ), f t) = 1/a * (1/a) := by
    field_simp at hm ⊢
    linear_combination hm
  constructor
  · simpa [f,g,a, IntegrableOn, Complex.exp_re, RCLike.re_to_complex] using hi.re
  · have h := integral_re hi
    rw [eq] at h
    simp [f,g,a,Complex.exp_re,RCLike.re_to_complex,Complex.div_re,Complex.div_im,
      Complex.normSq_apply] at h
    simp only [neg_mul]
    rw [h]
    ring

def x (t : ℝ) := (sin t - t*cos t)/2

theorem swing :
    (∀ t, deriv (deriv x) t + x t = sin t) ∧ x 0 = 0 ∧ deriv x 0 = 0 ∧
    ∀ p : ℝ, 0 < p → (∫ t in Ioi (0:ℝ), exp (-p*t)*x t) = 1/(p^2+1)^2 := by
  have d : deriv x = fun t => t*sin t/2 := by
    ext t
    have h := ((hasDerivAt_sin t).sub ((hasDerivAt_id' t).mul (hasDerivAt_cos t))).div_const 2
    erw [show deriv x t = _ from h.deriv]
    ring
  refine ⟨?_, by simp [x], by simp [d], ?_⟩
  · intro t
    rw [d]
    erw [(((hasDerivAt_id' t).mul (hasDerivAt_sin t)).div_const 2).deriv]
    unfold x
    ring
  · intro p hp
    obtain ⟨hi,he⟩ := sine hp 1
    simp only [one_mul,one_pow] at hi he
    obtain ⟨hj,hf⟩ := moment hp
    have e (t : ℝ) : exp (-p*t)*x t = (exp (-p*t)*sin t - t*(exp (-p*t)*cos t))/2 := by
      unfold x; ring
    simp_rw [e]
    rw [integral_div, integral_sub hi hj, he,hf]
    field_simp
    ring

end
end Arche.Lessons.Astra.ClaimsDevAnaLaplaceUniquePriceOfPromises1.Swing
