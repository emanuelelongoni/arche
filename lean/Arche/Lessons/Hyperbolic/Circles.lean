import Mathlib

noncomputable section
namespace Arche.Lessons.Hyperbolic.Circles
open Real UpperHalfPlane MeasureTheory Set

def Y (r t : ℝ) := cosh r + sinh r * cos t
def X (r t : ℝ) := sinh r * sin t

lemma pos {r : ℝ} (hr : 0 ≤ r) (t : ℝ) : 0 < Y r t := by
  have h : 0 ≤ sinh r := sinh_nonneg_iff.mpr hr
  unfold Y
  nlinarith [neg_one_le_cos t, cosh_sub_sinh r, exp_pos (-r)]

/-- geo.hyperbolic.circles.proof, step 1 with the shift and scaling included. -/
theorem circle (z w : ℍ) {r : ℝ} (hr : 0 ≤ r) :
    dist z w = r ↔ (z.re-w.re)^2 + (z.im-w.im*cosh r)^2 = (w.im*sinh r)^2 := by
  rw [← cosh_strictMonoOn.injOn.eq_iff (show dist z w ∈ Ici (0:ℝ) from dist_nonneg) hr,
    cosh_dist', div_eq_iff (by have := z.im_pos; have := w.im_pos; positivity),
    mul_pow w.im (sinh r), sinh_sq]
  constructor <;> intro h <;> linear_combination h

lemma primitive {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    HasDerivAt (fun u => u - 2*arctan (X r u / (1 + Y r u))) (1/Y r t) t := by
  have hy := pos hr t
  have dx : HasDerivAt (X r) (sinh r * cos t) t := (hasDerivAt_sin t).const_mul _
  have dy : HasDerivAt (fun u => 1 + Y r u) (sinh r * -sin t) t :=
    (((hasDerivAt_cos t).const_mul (sinh r)).const_add (cosh r)).const_add 1
  have norm : X r t ^ 2 + (1 + Y r t)^2 = 2*(1+cosh r)*Y r t := by
    unfold X Y
    rw [mul_pow,sin_sq]
    linear_combination -(cosh_sq_sub_sinh_sq r)
  have e := (hasDerivAt_id' t).sub (((dx.div dy (by dsimp; positivity)).arctan).const_mul 2)
  convert e using 1
  dsimp
  have hp := cosh_pos r
  have n : 0 < 1+(X r t/(1+Y r t))^2 := by positivity
  field_simp
  unfold X Y at *
  linear_combination (1-(cosh r+sinh r*cos t))*norm -
    2*(cosh r+sinh r*cos t)*(cosh_sq_sub_sinh_sq r) +
    2*(cosh r+sinh r*cos t)*sinh r^2*(sin_sq_add_cos_sq t)

/-- geo.hyperbolic.circles.proof, step 2, the length integral. -/
theorem length {r : ℝ} (hr : 0 ≤ r) :
    (∫ t in (0:ℝ)..2*π, sinh r / Y r t) = 2*π*sinh r := by
  have i : Continuous (fun t => 1/Y r t) :=
    Continuous.div continuous_const (show Continuous (Y r) by unfold Y; fun_prop) (fun t => (pos hr t).ne')
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => primitive hr t) (i.intervalIntegrable 0 (2*π))
  simp [X] at e
  simp_rw [div_eq_mul_inv]
  rw [intervalIntegral.integral_const_mul, e, mul_comm]

lemma jacobian {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    |cosh r * sin t * (-sinh r * sin t) -
      sinh r * cos t * (sinh r + cosh r * cos t)| = sinh r * Y r t := by
  have h := sinh_nonneg_iff.mpr hr
  have e : cosh r * sin t * (-sinh r * sin t) -
      sinh r * cos t * (sinh r + cosh r * cos t) = -(sinh r * Y r t) := by
    unfold Y
    linear_combination -cosh r * sinh r * (sin_sq_add_cos_sq t)
  rw [e, abs_neg, abs_of_nonneg (mul_nonneg h (pos hr t).le)]

/-- geo.hyperbolic.circles.proof, step 3 in radial coordinates. -/
theorem radial {r : ℝ} (hr : 0 ≤ r) :
    (∫ u in (0:ℝ)..r, ∫ t in (0:ℝ)..2*π, sinh u / Y u t) = 2*π*(cosh r-1) := by
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hasDerivAt_cosh t) (continuous_sinh.intervalIntegrable 0 r)
  rw [← cosh_zero, ← e, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le hr] at hu
  exact length hu.1


open scoped ENNReal Pointwise
def chart (p : ℝ × ℝ) := (X p.1 p.2, Y p.1 p.2)
def dom (r : ℝ) := Ioc 0 r ×ˢ Ioc 0 (2*π)

def J (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
    !![cosh p.1 * sin p.2, sinh p.1 * cos p.2;
      sinh p.1 + cosh p.1 * cos p.2, -sinh p.1 * sin p.2]).toContinuousLinearMap

lemma derivative (p : ℝ × ℝ) : HasFDerivAt chart (J p) p := by
  unfold J
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  have s := (hasDerivAt_sinh p.1).comp_hasFDerivAt p (hasFDerivAt_fst (𝕜 := ℝ))
  have c := (hasDerivAt_cosh p.1).comp_hasFDerivAt p (hasFDerivAt_fst (𝕜 := ℝ))
  convert! HasFDerivAt.prodMk
    (s.mul ((hasDerivAt_sin p.2).comp_hasFDerivAt p hasFDerivAt_snd))
    (c.add (s.mul ((hasDerivAt_cos p.2).comp_hasFDerivAt p hasFDerivAt_snd))) using 2 <;>
    simp [smul_smul,add_smul,smul_neg] <;> module

def atPoint (u t : ℝ) (hu : 0 ≤ u) : ℍ := ⟨⟨X u t,Y u t⟩,pos hu t⟩

open UpperHalfPlane (I)
lemma radius (u t : ℝ) (hu : 0 ≤ u) : dist (atPoint u t hu) I = u := by
  rw [circle _ _ hu, I_re, I_im]
  change (X u t - 0)^2 + (Y u t - 1*cosh u)^2 = _
  unfold X Y
  linear_combination sinh u^2 * (sin_sq_add_cos_sq t)

lemma injective (r : ℝ) : InjOn chart (dom r) := by
  rintro ⟨u,t⟩ ⟨⟨hu,_⟩,ht,ht'⟩ ⟨v,s⟩ ⟨⟨hv,_⟩,hs,hs'⟩ e
  change (X u t,Y u t) = (X v s,Y v s) at e
  have ep : atPoint u t hu.le = atPoint v s hv.le := by
    apply UpperHalfPlane.ext
    exact Complex.ext (congrArg Prod.fst e) (congrArg Prod.snd e)
  have eu := radius u t hu.le
  rw [ep, radius] at eu
  subst v
  obtain ⟨ex,ey⟩ := Prod.mk.inj e
  have h := (sinh_pos_iff.mpr hu).ne'
  have st := mul_left_cancel₀ h ex
  have ct := mul_left_cancel₀ h (add_left_cancel ey)
  change sin t = sin s at st
  change cos t = cos s at ct
  have ts : t-s = 0 := by
    apply (cos_eq_one_iff_of_lt_of_lt (by linarith) (by linarith)).mp
    rw [cos_sub,st,ct,← sq,← sq,cos_sq_add_sin_sq]
  rw [sub_eq_zero.mp ts]


lemma parameter {x y : ℝ} (h : x^2+y^2=1) :
    ∃ t ∈ Ioc 0 (2*π), sin t = x ∧ cos t = y := by
  have c := cos_arccos (show -1 ≤ y by nlinarith) (show y ≤ 1 by nlinarith)
  have s : sin (arccos y) = |x| := by
    rw [sin_arccos, show 1-y^2=x^2 by linarith, sqrt_sq_eq_abs]
  have p := arccos_le_pi y
  by_cases hx : 0 < x
  · exact ⟨_,⟨arccos_pos.mpr (by nlinarith),by linarith [pi_pos]⟩,
      s.trans (abs_of_pos hx),c⟩
  · refine ⟨2*π-arccos y,⟨by linarith [pi_pos],by linarith [arccos_nonneg y]⟩,?_,?_⟩
    · rw [sin_two_pi_sub,s,abs_of_nonpos (le_of_not_gt hx),neg_neg]
    · rw [cos_two_pi_sub,c]

lemma image (r : ℝ) :
    chart '' dom r = Complex.measurableEquivRealProd ''
      (UpperHalfPlane.coe '' Metric.closedBall I r \ {Complex.I}) := by
  ext p
  constructor
  · rintro ⟨⟨u,t⟩,⟨⟨hu,hr⟩,_⟩,rfl⟩
    let z := atPoint u t hu.le
    have d : dist z I = u := radius _ _ _
    refine ⟨z,⟨⟨z,Metric.mem_closedBall.mpr (d.le.trans hr),rfl⟩,?_⟩,rfl⟩
    intro e
    have ez : z = I := UpperHalfPlane.ext e
    rw [ez,dist_self] at d
    exact hu.ne d
  · rintro ⟨_,⟨⟨z,hz,rfl⟩,hne⟩,rfl⟩
    let u := dist z I
    have hu : 0 < u := dist_pos.mpr (fun e => hne (by rw [e]; rfl))
    have h := (circle z I hu.le).mp (rfl : dist z I = u)
    rw [I_re, I_im, sub_zero,one_mul,one_mul] at h
    have hs := sinh_pos_iff.mpr hu
    obtain ⟨t,ht,st,ct⟩ := parameter (x := z.re/sinh u) (y := (z.im-cosh u)/sinh u)
      (by rw [div_pow,div_pow,← add_div,h,div_self (by positivity)])
    refine ⟨(u,t),⟨⟨hu,hz⟩,ht⟩,?_⟩
    change (X u t,Y u t) = (z.re,z.im)
    unfold X Y
    rw [st,ct,mul_div_cancel₀ _ hs.ne',mul_div_cancel₀ _ hs.ne',add_sub_cancel]

lemma weighted (r : ℝ) :
    volume (Metric.closedBall I r) =
      ∫⁻ p in dom r, ENNReal.ofReal (sinh p.1 / Y p.1 p.2) := by
  let f := fun p : ℝ × ℝ => (↑((1 / ‖p.2‖₊)^2 : NNReal) : ℝ≥0∞)
  have e : volume (Metric.closedBall I r) = ∫⁻ p in chart '' dom r, f p := by
    rw [volume_eq_lintegral, image, ← Complex.volume_preserving_equiv_real_prod.setLIntegral_comp_emb
      Complex.measurableEquivRealProd.measurableEmbedding,
      Measure.restrict_congr_set (sdiff_ae_eq_self.mpr (measure_mono_null inter_subset_right (measure_singleton Complex.I)))]
    rfl
  rw [e, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
    (measurableSet_Ioc.prod measurableSet_Ioc)
    (fun p _ => (derivative p).hasFDerivWithinAt) (injective r)]
  apply setLIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_Ioc)
  intro p hp
  have hu := hp.1.1
  have hy := pos hu.le p.2
  have hs := sinh_pos_iff.mpr hu
  have det : |(J p).det| = sinh p.1 * Y p.1 p.2 := by
    simp only [J,LinearMap.det_toContinuousLinearMap,LinearMap.det_toLin,Matrix.det_fin_two_of]
    exact jacobian hu.le _
  simp only [det,f,chart,← ENNReal.ofReal_coe_nnreal]
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  simp [abs_of_pos hy]
  field_simp


lemma integral_convert {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hc : ContinuousOn f (Icc a b)) (hn : ∀ t ∈ Ioc a b, 0 ≤ f t) :
    (∫⁻ t in Ioc a b, ENNReal.ofReal (f t)) =
      ENNReal.ofReal (∫ t in a..b, f t) := by
  rw [intervalIntegral.integral_of_le hab, ofReal_integral_eq_lintegral_ofReal
    (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self) (ae_restrict_of_forall_mem measurableSet_Ioc hn)]

/-- geo.hyperbolic.circles.proof. Area of the closed metric disc at any center. -/
theorem disc (w : ℍ) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.closedBall w r) = ENNReal.ofReal (2*π*(cosh r-1)) := by
  have move : volume (Metric.closedBall w r) = volume (Metric.closedBall I r) := by
    let g := Matrix.SpecialLinearGroup.mapGL ℝ w.toSL2R
    have e : g • I = w := toSL2R_smul_I w
    have m : volume (w.toSL2R • Metric.closedBall I r) = volume (Metric.closedBall I r) := measure_smul volume g _
    rwa [Metric.smul_closedBall,toSL2R_smul_I] at m
  rw [move, weighted, dom, Measure.volume_eq_prod, setLIntegral_prod _
    (by unfold Y; fun_prop)]
  have out := integral_convert hr (f := fun u => 2*π*sinh u) (by fun_prop)
    (fun u hu => by have := sinh_pos_iff.mpr hu.1; positivity)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hasDerivAt_cosh t) (continuous_sinh.intervalIntegrable 0 r)
  rw [intervalIntegral.integral_const_mul,e,cosh_zero] at out
  rw [← out]
  apply setLIntegral_congr_fun measurableSet_Ioc
  intro u hu
  have su := sinh_pos_iff.mpr hu.1
  have c : Continuous (Y u) := by unfold Y; fun_prop
  dsimp only
  rw [integral_convert (a := 0) (b := 2*π) (f := fun t => sinh u / Y u t) (by positivity)
    (Continuous.div continuous_const c (fun t => (pos hu.1.le t).ne')).continuousOn
    (fun t _ => div_nonneg su.le (pos hu.1.le t).le), length hu.1.le]


def path (w : ℍ) (r t : ℝ) : ℂ := ⟨w.re+w.im*X r t,w.im*Y r t⟩

/-- geo.hyperbolic.circles.proof. Hyperbolic speed integrated on the shifted circle. -/
theorem circumference (w : ℍ) {r : ℝ} (hr : 0 ≤ r) :
    (∫ t in (0:ℝ)..2*π, ‖deriv (path w r) t‖ / (path w r t).im) = 2*π*sinh r := by
  rw [← length hr]
  apply intervalIntegral.integral_congr
  intro t _
  have dx := (((hasDerivAt_sin t).const_mul (sinh r)).const_mul w.im).const_add w.re
  have dy := (((hasDerivAt_cos t).const_mul (sinh r)).const_add (cosh r)).const_mul w.im
  have d : HasDerivAt (path w r)
      (⟨w.im*(sinh r*cos t),w.im*(sinh r * -sin t)⟩ : ℂ) t := by
    convert dx.ofReal_comp.add (dy.ofReal_comp.mul_const Complex.I) using 1
    · funext u; exact (Complex.re_add_im (path w r u)).symm
    · exact (Complex.re_add_im _).symm
  dsimp only
  rw [d.deriv]
  have hw := w.im_pos
  have hs := sinh_nonneg_iff.mpr hr
  have norm : ‖(⟨w.im*(sinh r*cos t),w.im*(sinh r * -sin t)⟩ : ℂ)‖ = w.im*sinh r := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [Complex.sq_norm,Complex.normSq_apply]
    dsimp
    linear_combination w.im^2*sinh r^2*(sin_sq_add_cos_sq t)
  rw [norm]
  exact mul_div_mul_left _ _ hw.ne'

/-- geo.hyperbolic.circles.proof. Locus, parametrized circumference and disc area. -/
theorem circles (w : ℍ) {r : ℝ} (hr : 0 < r) :
    (∀ z : ℍ, dist z w = r ↔
      (z.re-w.re)^2 + (z.im-w.im*cosh r)^2 = (w.im*sinh r)^2) ∧
    (∫ t in (0:ℝ)..2*π, ‖deriv (path w r) t‖ / (path w r t).im) = 2*π*sinh r ∧
    volume (Metric.closedBall w r) = ENNReal.ofReal (2*π*(cosh r-1)) :=
  ⟨fun z => circle z w hr.le, circumference w hr.le, disc w hr.le⟩

end Arche.Lessons.Hyperbolic.Circles
