import Arche.Lessons.AnalyticPrimes.NewmanContour

namespace Arche.Lessons.AnalyticPrimes.Newman
open Complex Filter MeasureTheory Set NewmanContour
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

private lemma arcBound (hR : 0 < R) (hb : 0 ≤ B) {r : ℝ} (hr : |r| = R)
    (u : ℂ → ℂ) (hu : ∀ w : ℂ, ‖w‖ = R → 0 < r * w.re →
      ‖u w * weight R T w‖ ≤ 2*B/R^2) :
    ‖arc r (fun w => u w * weight R T w)‖ ≤ 2 * Real.pi * B / R := by
  have hp := Real.pi_pos
  unfold arc along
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

/-- nt.analytic.newman.proof, steps 2 and 3. Integrating each bound gives 2πB/R. Here `G` is any
function that is the transform for `Re z > 0`. -/
theorem semicircles (hm : Measurable f) (hf : ∀ t ≥ 0, ‖f t‖ ≤ B)
    (ht : 0 ≤ T) (hR : 0 < R) {G : ℂ → ℂ}
    (hg : ∀ z : ℂ, 0 < z.re → G z = ∫ t in Ioi (0:ℝ), integrand f z t) :
    ‖arc R (fun w => (G w - truncG f T w) * weight R T w)‖ ≤ 2 * Real.pi * B / R ∧
    ‖arc (-R) (fun w => truncG f T w * weight R T w)‖ ≤ 2 * Real.pi * B / R := by
  have hb := (norm_nonneg _).trans (hf 0 le_rfl)
  constructor
  · refine arcBound hR hb (abs_of_pos hR) (fun w => G w - truncG f T w) fun w hw hx => ?_
    have hx := pos_of_mul_pos_right hx hR.le
    rw [hg w hx]
    exact (circleBounds hm hf ht hR hw).1 hx
  · refine arcBound hR hb (by rw [abs_neg, abs_of_pos hR]) (truncG f T) ?_
    intro w hw hx
    apply (circleBounds hm hf ht hR hw).2
    by_contra! h
    exact hx.not_ge (mul_nonpos_of_nonpos_of_nonneg (by linarith) h)

/-- The truncated transform is entire. -/
theorem truncG_entire (hm : Measurable f) (hf : ∀ t ≥ 0, ‖f t‖ ≤ B) (T : ℝ) :
    Differentiable ℂ (truncG f T) := by
  intro z
  have hb := (norm_nonneg _).trans (hf 0 le_rfl)
  have bd (w : ℂ) (hw : w ∈ Metric.ball z 1) (t : ℝ) (ht : t ∈ Ioc 0 T) :
      ‖integrand f w t‖ ≤ B * Real.exp ((‖z‖+1) * T) := by
    refine (major hf ht.1.le).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hb)
    have h1 : -w.re ≤ ‖z‖ + 1 := by
      have := norm_sub_norm_le w z
      rw [mem_ball_iff_norm] at hw
      linarith [neg_abs_le w.re, abs_re_le_norm w]
    exact (mul_le_mul_of_nonneg_right h1 ht.1.le).trans
      (mul_le_mul_of_nonneg_left ht.2 (by positivity))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioc 0 T)) (F := integrand f)
    (F' := fun w t => integrand f w t * (-t))
    (bound := fun _ => B * Real.exp ((‖z‖+1) * T) * T)
    (Metric.ball_mem_nhds z one_pos)
    (Eventually.of_forall fun w => by unfold integrand; fun_prop)
    ?_ (by unfold integrand; fun_prop) ?_ (integrableOn_const (by simp)) ?_).2.differentiableAt
  · refine (integrableOn_const (C := B * Real.exp ((‖z‖+1) * T)) (by simp)).mono'
      (by unfold integrand; fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact bd z (Metric.mem_ball_self one_pos) t ht
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht w hw
    rw [norm_mul, norm_neg, Complex.norm_of_nonneg ht.1.le]
    exact mul_le_mul (bd w hw t ht) ht.2 ht.1.le (by positivity)
  · filter_upwards with t w _
    have := (((hasDerivAt_id' w).neg.mul_const (t:ℂ)).cexp).const_mul (f t)
    refine this.congr_deriv ?_
    simp only [integrand, Pi.neg_apply]
    ring

/-- The compactness step: a number `δ = R sin α` and an open convex set between `K` and `U`. -/
theorem room (hR : 0 < R) {U : Set ℂ} (hU : IsOpen U) (hsub : {z : ℂ | 0 ≤ z.re} ⊆ U) :
    ∃ α : ℝ, 0 < α ∧ α < Real.pi/2 ∧ ∃ V : Set ℂ, IsOpen V ∧ Convex ℝ V ∧
      K R (R * Real.sin α) ⊆ V ∧ V ⊆ U := by
  let D : Set ℂ := Metric.closedBall 0 R ∩ {z | 0 ≤ z.re}
  have cD : IsCompact D := (isCompact_closedBall 0 R).inter_right
    (isClosed_le continuous_const continuous_re)
  have vD : Convex ℝ D := (convex_closedBall 0 R).inter (convex_halfSpace_re_ge 0)
  obtain ⟨ε, he, h⟩ := cD.exists_thickening_subset_open hU (fun z hz => hsub hz.2)
  have hq : 0 < ε / (2*R) := by positivity
  refine ⟨min (Real.pi/4) (ε / (2*R)), lt_min (by positivity) hq,
    (min_le_left _ _).trans_lt (by linarith [Real.pi_pos]),
    _, Metric.isOpen_thickening, vD.thickening ε, ?_, h⟩
  have small : R * Real.sin (min (Real.pi/4) (ε / (2*R))) < ε := by
    have h1 := (Real.sin_le (lt_min (by positivity) hq).le).trans
      (min_le_right (Real.pi/4) (ε / (2*R)))
    have h2 := mul_le_mul_of_nonneg_left h1 hR.le
    have h3 : R * (ε / (2*R)) = ε / 2 := by field_simp
    linarith
  rintro z ⟨hz, hx⟩
  rw [Metric.mem_thickening_iff]
  by_cases p : 0 ≤ z.re
  · exact ⟨z, ⟨by simpa using hz, p⟩, by simpa using he⟩
  push Not at p
  refine ⟨z.im * I, ⟨by simpa using (abs_im_le_norm z).trans hz, by simp⟩, ?_⟩
  rw [dist_eq, show z - z.im * I = (z.re : ℂ) by
    apply Complex.ext <;> simp, norm_real, Real.norm_eq_abs, abs_of_neg p]
  linarith

/-- nt.analytic.newman.proof, steps 1 to 3 together for one radius: `2π|g(0) - g_T(0)|` is at
most `4πB/R` plus a term that tends to `0`. -/
theorem oneRadius (hm : Measurable f) (hf : ∀ t ≥ 0, ‖f t‖ ≤ B) (hR : 0 < R)
    {G : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hsub : {z : ℂ | 0 ≤ z.re} ⊆ U)
    (hG : DifferentiableOn ℂ G U)
    (hg : ∀ z : ℂ, 0 < z.re → G z = ∫ t in Ioi (0:ℝ), integrand f z t) :
    ∃ E : ℝ → ℂ, Tendsto E atTop (𝓝 0) ∧ ∀ T ≥ 0,
      2 * Real.pi * ‖G 0 - truncG f T 0‖ ≤ 2 * (2 * Real.pi * B / R) + ‖E T‖ := by
  obtain ⟨α, h0, h1, V, oV, cV, hK, hV⟩ := room hR hU hsub
  have dG := hG.mono hV
  have hS : ∀ z ∈ S R (R * Real.sin α), z ≠ 0 := fun z hz => hz.2.2
  have cG : ContinuousOn G (S R (R * Real.sin α)) := dG.continuousOn.mono fun z hz => hK hz.1
  have cW (T : ℝ) : ContinuousOn (weight R T) (S R (R * Real.sin α)) :=
    quotient_cont (h := fun z => exp (z * T) * (1 + z^2 / (R:ℂ)^2))
      (by fun_prop : Continuous fun z : ℂ => exp (z * T) * (1 + z^2 / (R:ℂ)^2)).continuousOn hS
  refine ⟨fun T => left R α (fun z => G z * weight R T z), ?_, fun T hT => ?_⟩
  · have cq : Continuous fun z : ℂ => 1 + z^2 / (R:ℂ)^2 := by fun_prop
    have cu : ContinuousOn (fun z => G z * (1 + z^2 / (R:ℂ)^2) / z) (S R (R * Real.sin α)) :=
      quotient_cont (h := fun z => G z * (1 + z^2 / (R:ℂ)^2)) (cG.mul cq.continuousOn) hS
    have := left_tendsto hR h0 h1 cu
    refine this.congr fun T => ?_
    congr 1
    ext z
    unfold weight
    ring
  have dT := truncG_entire hm hf T
  have dW : Differentiable ℂ fun z : ℂ => exp (z * T) * (1 + z^2 / (R:ℂ)^2) := by fun_prop
  -- Step 1
  have s1 := residue hR h0 h1 oV cV hK
    (h := fun z => (G z - truncG f T z) * (exp (z * T) * (1 + z^2 / (R:ℂ)^2)))
    ((dG.sub dT.differentiableOn).mul dW.differentiableOn)
  -- Step 3, the replacement of the path
  have s3 := deform hR h0 h1 (dT.mul dW)
  simp only [Pi.mul_apply, mul_div_assoc] at s1 s3
  have ew (z : ℂ) : exp (z * T) * ((1 + z^2 / (R:ℂ)^2) / z) = weight R T z := by
    rw [weight, mul_div_assoc]
  simp only [ew] at s1 s3
  simp only [sub_mul (G _)] at s1
  rw [left_sub hR h0 h1 (u := fun z => G z * weight R T z)
    (v := fun z => truncG f T z * weight R T z) (cG.mul (cW T))
    (dT.continuous.continuousOn.mul (cW T)), s3] at s1
  simp only [← sub_mul (G _)] at s1
  obtain ⟨b1, b2⟩ := semicircles hm hf hT hR hg
  have e : 2 * Real.pi * I * (G 0 - truncG f T 0) =
      arc R (fun w => (G w - truncG f T w) * weight R T w) +
      (left R α (fun z => G z * weight R T z) -
        arc (-R) (fun w => truncG f T w * weight R T w)) := by
    rw [s1]
    simp
  have n := congrArg norm e
  rw [norm_mul, norm_mul, norm_mul, norm_I, norm_ofNat, norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos, mul_one] at n
  rw [n]
  refine (norm_add_le _ _).trans ?_
  have := norm_sub_le (left R α (fun z => G z * weight R T z))
    (arc (-R) (fun w => truncG f T w * weight R T w))
  linarith

/-- nt.analytic.newman.proof, step 4, for a function measurable on the whole line. -/
theorem limit (hm : Measurable f) (hf : ∀ t ≥ 0, ‖f t‖ ≤ B)
    {G : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hsub : {z : ℂ | 0 ≤ z.re} ⊆ U)
    (hG : DifferentiableOn ℂ G U)
    (hg : ∀ z : ℂ, 0 < z.re → G z = ∫ t in Ioi (0:ℝ), integrand f z t) :
    Tendsto (fun T => truncG f T 0) atTop (𝓝 (G 0)) := by
  have hb := (norm_nonneg _).trans (hf 0 le_rfl)
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨R, hR⟩ := exists_gt (4 * B / ε)
  have hR0 : 0 < R := lt_of_le_of_lt (by positivity) hR
  obtain ⟨E, hE, h⟩ := oneRadius hm hf hR0 hU hsub hG hg
  have hp := Real.pi_pos
  filter_upwards [eventually_ge_atTop 0, hE.norm.eventually
    (gt_mem_nhds (show ‖(0:ℂ)‖ < Real.pi * ε by simpa using mul_pos hp he))] with T hT hET
  have a := h T hT
  have b : 2 * (2 * Real.pi * B / R) < Real.pi * ε := by
    rw [div_lt_iff₀ he] at hR
    rw [← mul_div_assoc, div_lt_iff₀ hR0]
    nlinarith
  rw [dist_eq, norm_sub_rev]
  by_contra! c
  nlinarith

/-- nt.analytic.newman.proof. Newman's theorem. The function `f` is measurable and bounded on
`[0,∞)`; its values elsewhere play no role. -/
theorem newman {f : ℝ → ℂ} (hm : Measurable ((Ici (0:ℝ)).domRestrict f))
    (hf : ∃ B, ∀ t ≥ 0, ‖f t‖ ≤ B) {G : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hsub : {z : ℂ | 0 ≤ z.re} ⊆ U) (hG : DifferentiableOn ℂ G U)
    (hg : ∀ z : ℂ, 0 < z.re → G z = ∫ t in Ioi (0:ℝ), f t * exp (-z * t)) :
    Tendsto (fun T : ℝ => ∫ t in (0:ℝ)..T, f t) atTop (𝓝 (G 0)) := by
  obtain ⟨B, hB⟩ := hf
  let F := (Ici (0:ℝ)).indicator f
  have eF {t : ℝ} (ht : 0 ≤ t) : F t = f t := indicator_of_mem (s := Ici (0:ℝ)) ht f
  have mF : Measurable F := by
    refine measurable_of_restrict_of_restrict_compl (measurableSet_Ici (a := (0:ℝ))) ?_ ?_
    · exact (show (Ici (0:ℝ)).domRestrict f = (Ici (0:ℝ)).domRestrict F from
        funext fun t => (eF t.2).symm) ▸ hm
    · exact (show (fun _ => (0:ℂ)) = (Ici (0:ℝ))ᶜ.domRestrict F from
        funext fun t => (indicator_of_notMem t.2 f).symm) ▸ measurable_const
  have L := limit mF (B := B) (fun t ht => by rw [eF ht]; exact hB t ht) hU hsub hG (fun z hz => by
    rw [hg z hz]
    exact setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => by
      simp only [integrand, eF ht.le])
  refine L.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with T hT
  rw [intervalIntegral.integral_of_le hT, truncG]
  exact setIntegral_congr_fun measurableSet_Ioc fun t ht => by
    simp only [integrand, eF ht.1.le, neg_zero, zero_mul, exp_zero, mul_one]

end
end Arche.Lessons.AnalyticPrimes.Newman
