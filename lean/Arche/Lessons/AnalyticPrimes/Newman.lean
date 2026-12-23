import Mathlib

namespace Arche.Lessons.AnalyticPrimes.Newman
open Complex Filter MeasureTheory Set
open scoped Topology ComplexConjugate
noncomputable section

def integrand (f : ℝ → ℂ) (z : ℂ) (t : ℝ) := f t * exp (-z * t)
def truncG (f : ℝ → ℂ) (T : ℝ) (z : ℂ) := ∫ t in Ioc 0 T, integrand f z t
def weight (R T : ℝ) (z : ℂ) := exp (z * T) * (1 + z ^ 2 / (R : ℂ)^2) / z

variable {B R T : ℝ} {z : ℂ} {f : ℝ → ℂ}

private lemma major (hf : ∀ t ≥ 0, ‖f t‖ ≤ B) {t : ℝ} (ht : 0 ≤ t) :
    ‖integrand f z t‖ ≤ B * Real.exp (-z.re * t) := by
  simp only [integrand, norm_mul, norm_exp, mul_re, neg_re, ofReal_re, ofReal_im,
    mul_zero, sub_zero]
  exact mul_le_mul_of_nonneg_right (hf t ht) (Real.exp_pos _).le

/-- nt.analytic.newman.proof, step 2. Bound the Laplace tail on the right. -/
theorem rightTail (hm : Measurable f) (hf : ∀ t ≥ 0, ‖f t‖ ≤ B)
    (ht : 0 ≤ T) (hz : 0 < z.re) :
    ‖(∫ t in Ioi 0, integrand f z t) - truncG f T z‖ ≤
      B * Real.exp (-z.re * T) / z.re := by
  have H : IntegrableOn (integrand f z) (Ioi 0) := by
    refine ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hz) 0).const_mul B).mono'
      (by unfold integrand; fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t h using major hf (le_of_lt h)
  have e := setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (H.mono_set (show Ioc 0 T ⊆ Ioi 0 from Ioc_subset_Ioi_self)) (H.mono_set (Ioi_subset_Ioi ht))
  rw [Ioc_union_Ioi_eq_Ioi ht] at e
  rw [truncG, e, add_sub_cancel_left]
  refine (norm_integral_le_of_norm_le
    ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hz) T).const_mul B) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t h using major hf (ht.trans (le_of_lt h))
  · rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos hz), neg_div_neg_eq, mul_div_assoc]

/-- nt.analytic.newman.proof, step 2. The weight cancels the real-part denominator. -/
theorem weightNorm (hR : 0 < R) (hz : ‖z‖ = R) (T : ℝ) :
    ‖weight R T z‖ = Real.exp (z.re*T) * (2 * |z.re| / R^2) := by
  have nz : z ≠ 0 := norm_ne_zero_iff.mp (hz ▸ hR.ne' : ‖z‖ ≠ 0)
  have nr : (R : ℂ) ≠ 0 := ofReal_ne_zero.mpr hR.ne'
  have e : z * conj z = (R : ℂ)^2 := by rw [mul_conj', hz]
  have c : z + conj z = 2 * (z.re : ℂ) := by apply Complex.ext <;> simp; ring
  have u : (1 + z^2 / (R : ℂ)^2) / z = 2 * (z.re : ℂ) / (R : ℂ)^2 := by
    rw [← c]
    field_simp
    linear_combination -e
  rw [weight, mul_div_assoc, u, norm_mul, norm_exp, mul_re, ofReal_re, ofReal_im,
    mul_zero, sub_zero, norm_div, norm_mul, norm_pow, Complex.norm_of_nonneg hR.le,
    norm_real, Real.norm_eq_abs, norm_ofNat]

/-- nt.analytic.newman.proof, step 3. Bound the truncation on the left semicircle. -/
theorem leftTrunc (hf : ∀ t ≥ 0, ‖f t‖ ≤ B) (hz : z.re < 0) (T : ℝ) :
    ‖truncG f T z‖ ≤ B * Real.exp (-z.re * T) / |z.re| := by
  have hb := (norm_nonneg _).trans (hf 0 le_rfl)
  have H := (integrableOn_exp_mul_Iic (neg_pos.mpr hz) T).const_mul B
  refine (norm_integral_le_of_norm_le
    (IntegrableOn.mono_set H (show Ioc 0 T ⊆ Iic T from Ioc_subset_Iic_self)) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t h using major hf h.1.le
  refine (setIntegral_mono_set H (Eventually.of_forall fun t =>
    mul_nonneg hb (Real.exp_pos _).le) (Eventually.of_forall fun t (h : t ∈ Ioc 0 T) => h.2)).trans ?_
  rw [integral_const_mul, integral_exp_mul_Iic (neg_pos.mpr hz), abs_of_neg hz, mul_div_assoc]

private lemma cancel (hR : 0 < R) (hz : ‖z‖ = R) (hx : z.re ≠ 0)
    (w : ℂ) (hw : ‖w‖ ≤ B * Real.exp (-z.re*T) / |z.re|) :
    ‖w * weight R T z‖ ≤ 2*B/R^2 := by
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_right hw (norm_nonneg _)).trans ?_
  rw [weightNorm hR hz, neg_mul, Real.exp_neg]
  have := abs_pos.mpr hx
  exact le_of_eq (by field_simp)

/-- nt.analytic.newman.proof, steps 2 and 3. Both weighted integrands on the circle. -/
theorem circleBounds (hm : Measurable f) (hf : ∀ t ≥ 0, ‖f t‖ ≤ B)
    (ht : 0 ≤ T) (hR : 0 < R) (hz : ‖z‖ = R) :
    (0 < z.re → ‖((∫ t in Ioi 0, integrand f z t) - truncG f T z) * weight R T z‖ ≤ 2*B/R^2) ∧
    (z.re < 0 → ‖truncG f T z * weight R T z‖ ≤ 2*B/R^2) := by
  constructor
  · intro hx
    apply cancel hR hz hx.ne'
    rw [abs_of_pos hx]
    exact rightTail hm hf ht hx
  · intro hx
    exact cancel hR hz hx.ne _ (leftTrunc hf hx T)

open Real in
def arc (r : ℝ) (u : ℂ → ℂ) :=
  ∫ θ in (-(π/2))..(π/2), deriv (circleMap 0 r) θ * u (circleMap 0 r θ)

private lemma arcBound (hR : 0 < R) (hb : 0 ≤ B) {r : ℝ} (hr : |r| = R)
    (u : ℂ → ℂ) (hu : ∀ w : ℂ, ‖w‖ = R → 0 < r * w.re →
      ‖u w * weight R T w‖ ≤ 2*B/R^2) :
    ‖arc r (fun w => u w * weight R T w)‖ ≤ 2 * Real.pi * B / R := by
  have hp := Real.pi_pos
  unfold arc
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := R * (2*B/R^2)) ?_).trans ?_
  · intro θ hθ
    rw [uIoc_of_le (by linarith)] at hθ
    have hc := Real.cos_nonneg_of_mem_Icc (Ioc_subset_Icc_self hθ)
    have hn : ‖circleMap 0 r θ‖ = R := (norm_circleMap_zero r θ).trans hr
    rw [norm_mul, deriv_circleMap, norm_mul, hn, norm_I, mul_one]
    apply mul_le_mul_of_nonneg_left _ hR.le
    by_cases h : (circleMap 0 r θ).re = 0
    · rw [norm_mul, weightNorm hR hn, h]
      simp only [abs_zero, mul_zero, zero_div]
      positivity
    apply hu _ hn
    rw [circleMap_zero_re] at h ⊢
    have hr' : r ≠ 0 := left_ne_zero_of_mul h
    have hc' : 0 < Real.cos θ := lt_of_le_of_ne hc (right_ne_zero_of_mul h).symm
    rw [← mul_assoc, ← sq]
    exact mul_pos (sq_pos_of_ne_zero hr') hc'
  · rw [abs_of_pos (by linarith : 0 < Real.pi / 2 - -(Real.pi / 2))]
    exact le_of_eq (by field_simp; ring)

/-- nt.analytic.newman.proof. Integrating each bound gives 2πB/R. -/
theorem semicircles (hm : Measurable f) (hf : ∀ t ≥ 0, ‖f t‖ ≤ B)
    (ht : 0 ≤ T) (hR : 0 < R) :
    ‖arc R (fun w => ((∫ t in Ioi 0, integrand f w t) - truncG f T w) * weight R T w)‖ ≤
      2 * Real.pi * B / R ∧
    ‖arc (-R) (fun w => truncG f T w * weight R T w)‖ ≤ 2 * Real.pi * B / R := by
  have hb := (norm_nonneg _).trans (hf 0 le_rfl)
  constructor
  · exact arcBound hR hb (abs_of_pos hR)
      (fun w => (∫ t in Ioi 0, integrand f w t) - truncG f T w) fun w hw hx =>
        (circleBounds hm hf ht hR hw).1 (pos_of_mul_pos_right hx hR.le)
  · refine arcBound hR hb (by rw [abs_neg, abs_of_pos hR]) (truncG f T) ?_
    intro w hw hx
    apply (circleBounds hm hf ht hR hw).2
    by_contra! h
    exact hx.not_ge (mul_nonpos_of_nonpos_of_nonneg (by linarith) h)

end
end Arche.Lessons.AnalyticPrimes.Newman
