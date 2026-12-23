import Arche.Lessons.Forms.Homotopy
noncomputable section
open Real MeasureTheory Set Metric Arche.Lessons.Forms.Homotopy
open scoped ContDiff
namespace Arche.Lessons.Forms.Green

def unit (s : ℝ) : ℂ := cos s + sin s * Complex.I
def c (a : ℂ) (R : ℝ) (p : S) := a + (R*p.1 : ℝ) * unit (2*π*p.2)

lemma lengthUnit (s : ℝ) : ‖unit s‖ = 1 := by
  simp [unit]

lemma scale (f : ℝ → ℝ) {k : ℝ} (hk : 0 < k) (d : ℝ) :
    (∫ t in Icc (0-d) (k-d), f t) = ∫ s in J, k * f (k*s-d) := by
  unfold J
  rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (show 0-d ≤ k-d by linarith),
    ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_sub f hk.ne']
  simp [smul_eq_mul, hk.ne']

lemma polar (a : ℂ) (R : ℝ) (hr : 0 < R) (F : ℂ → ℝ)
    (hf : ContinuousOn F (closedBall a R)) :
    (∫ z in closedBall a R, F z) =
      ∫ r in J, ∫ s in J, 2*π*R^2*r * F (c a R (r,s)) := by
  let A := Icc 0 R
  let B := Icc (-π) π
  let f := fun p : S => p.1 * F (a - Complex.polarCoord.symm p)
  have mem (p : S) (hp : 0 ≤ p.1) :
      a - Complex.polarCoord.symm p ∈ closedBall a R ↔ p.1 ≤ R := by
    rw [mem_closedBall, dist_eq_norm, sub_right_comm, sub_self, zero_sub, norm_neg,
      Complex.norm_polarCoord_symm, abs_of_nonneg hp]
  have cont : ContinuousOn f (A ×ˢ B) := by
    have h : Continuous (fun p : S => a - Complex.polarCoord.symm p) := by
      simp only [Complex.polarCoord_symm_apply]
      fun_prop
    exact continuous_fst.continuousOn.mul (hf.comp h.continuousOn
      fun p hp => (mem p hp.1.1).mpr hp.1.2)
  have cut : (∫ z in closedBall a R, F z) = ∫ p in A ×ˢ B, f p := by
    rw [← integral_indicator measurableSet_closedBall,
      ← integral_sub_left_eq_self _ volume a, ← Complex.integral_comp_polarCoord_symm]
    have eq : polarCoord.target ∩ {p : S | p.1 ≤ R} = Ioc 0 R ×ˢ Ioo (-π) π := by
      ext p
      change ((0 < p.1 ∧ p.2 ∈ Ioo (-π) π) ∧ p.1 ≤ R) ↔
        (0 < p.1 ∧ p.1 ≤ R) ∧ p.2 ∈ Ioo (-π) π
      tauto
    trans ∫ p in polarCoord.target, {p : S | p.1 ≤ R}.indicator f p
    · apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
      intro p hp
      simp only [indicator, mem p (le_of_lt hp.1), mem_ofPred_eq, smul_eq_mul, f]
      split <;> simp
    rw [setIntegral_indicator (measurableSet_le measurable_fst measurable_const), eq,
      Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.prod_restrict,
      Measure.restrict_congr_set Ioc_ae_eq_Icc, Measure.restrict_congr_set Ioo_ae_eq_Icc]
  rw [cut, Measure.volume_eq_prod, setIntegral_prod f
    (cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc))]
  have outer := scale (fun r => ∫ s in B, f (r,s)) hr 0
  simp only [sub_zero] at outer
  unfold B at outer
  rw [outer]
  apply integral_congr_ae
  filter_upwards with r
  have inner := scale (fun s => f (R*r,s)) (show 0 < 2*π by positivity) π
  rw [zero_sub, show 2*π-π = π by ring] at inner
  rw [inner, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with s
  simp only [f, Complex.polarCoord_symm_apply, cos_sub_pi, sin_sub_pi, Complex.ofReal_neg, c, unit]
  rw [show a - (↑(R*r) : ℂ) * (-↑(cos (2*π*s)) + -↑(sin (2*π*s)) * Complex.I) =
      a + ↑(R*r) * (↑(cos (2*π*s)) + ↑(sin (2*π*s)) * Complex.I) by ring]
  ring


lemma cs (a : ℂ) (R : ℝ) : ContDiff ℝ ∞ (c a R) := by
  change ContDiff ℝ ∞ (fun p : S => a + Complex.ofRealCLM (R*p.1) *
    (Complex.ofRealCLM (cos (2*π*p.2)) + Complex.ofRealCLM (sin (2*π*p.2)) * Complex.I))
  fun_prop

lemma radial (a : ℂ) (R r s : ℝ) :
    fderiv ℝ (c a R) (r,s) e = R * unit (2*π*s) := by
  have h := ((cs a R).differentiable (by simp) (r,s)).hasFDerivAt.comp_hasDerivAt r
    ((hasDerivAt_id' r).prodMk (hasDerivAt_const r s))
  have d := (((hasDerivAt_id' r).const_mul R).ofReal_comp.mul_const (unit (2*π*s))).const_add a
  simp only [mul_one] at d
  exact h.unique d

lemma angular (a : ℂ) (R r s : ℝ) :
    fderiv ℝ (c a R) (r,s) b = (R*r : ℝ) * (2*π : ℝ) * (unit (2*π*s) * Complex.I) := by
  have h := ((cs a R).differentiable (by simp) (r,s)).hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_const s r).prodMk (hasDerivAt_id' s))
  have d := (hasDerivAt_id' s).const_mul (2*π)
  have q := ((d.cos.ofReal_comp.add (d.sin.ofReal_comp.mul_const Complex.I)).const_mul
    (↑(R*r) : ℂ)).const_add a
  refine (h.unique q).trans ?_
  simp only [unit, Complex.ofReal_mul, Complex.ofReal_neg, mul_one]
  rw [add_mul _ _ Complex.I, mul_assoc _ Complex.I Complex.I, Complex.I_mul_I]
  ring

def curl (W : ℂ → ℂ →L[ℝ] ℝ) (z : ℂ) :=
  fderiv ℝ W z 1 Complex.I - fderiv ℝ W z Complex.I 1

lemma det (L : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (u v : ℂ) :
    L u v - L v u = (u.re*v.im-u.im*v.re)*(L 1 Complex.I - L Complex.I 1) := by
  have decomp (z : ℂ) : z = z.re • (1:ℂ) + z.im • Complex.I := by
    simp [Complex.real_smul]
  conv_lhs => rw [decomp u, decomp v]
  simp only [map_add, map_smul, add_apply, smul_apply,
    smul_eq_mul]
  ring

lemma jac (a : ℂ) (R r s : ℝ) :
    let u := fderiv ℝ (c a R) (r,s) e
    let v := fderiv ℝ (c a R) (r,s) b
    u.re*v.im - u.im*v.re = 2*π*R^2*r := by
  simp only [radial, angular, unit]
  simp [-Complex.ofReal_cos,-Complex.ofReal_sin]
  linear_combination 2*π*R^2*r * (sin_sq_add_cos_sq (2*π*s))


def boundary (W : ℂ → ℂ →L[ℝ] ℝ) (a : ℂ) (R : ℝ) (s : ℝ) :=
  W (a + R * unit s) (R * (unit s * Complex.I))

lemma edges (W : ℂ → ℂ →L[ℝ] ℝ) (a : ℂ) (R : ℝ) :
    (edge (pull W (c a R) b) (1,·) - edge (pull W (c a R) b) (0,·)) -
    (edge (pull W (c a R) e) (·,1) - edge (pull W (c a R) e) (·,0)) =
    ∫ s in Icc 0 (2*π), boundary W a R s := by
  have side : edge (pull W (c a R) e) (·,1) = edge (pull W (c a R) e) (·,0) := by
    simp only [edge,pull,radial]
    simp [c,unit]
  have zero : edge (pull W (c a R) b) (0,·) = 0 := by
    simp [edge,pull,angular]
  have reparam := scale (boundary W a R) (show 0 < 2*π by positivity) 0
  simp only [sub_zero] at reparam
  rw [side,zero,sub_zero,sub_self,sub_zero,reparam]
  apply integral_congr_ae
  filter_upwards with s
  simp only [pull,angular,boundary,c,mul_one]
  rw [← smul_eq_mul (2*π) (W _ _), ← map_smul, Complex.real_smul]
  congr 1
  ring


lemma gamma (a : ℂ) (R s : ℝ) :
    HasDerivAt (fun t => a + R * unit t) (R * (unit s * Complex.I)) s := by
  have d := (hasDerivAt_id' s)
  have q := ((d.cos.ofReal_comp.add (d.sin.ofReal_comp.mul_const Complex.I)).const_mul
    (R : ℂ)).const_add a
  simpa only [Pi.add_apply,unit,add_mul _ _ Complex.I,mul_assoc _ Complex.I Complex.I,Complex.I_mul_I,
    mul_neg_one,sub_eq_add_neg,Complex.ofReal_neg,mul_one,add_comm] using q

set_option maxHeartbeats 600000 in
/-- ana.forms.green.proof. W has coefficients W z 1 and W z I in the real coordinate basis. -/
theorem green (W : ℂ → ℂ →L[ℝ] ℝ) (a : ℂ) (R : ℝ) (hr : 0 < R)
    (hw : ∀ z ∈ closedBall a R, ContDiffAt ℝ ∞ W z) :
    (∫ s in Icc 0 (2*π), W (a + R * unit s) (deriv (fun t => a + R * unit t) s)) =
      ∫ z in closedBall a R, curl W z := by
  have hcurl : ContinuousOn (curl W) (closedBall a R) := by
    intro z hz
    have d := ((hw z hz).fderiv_right (m := 1) (by simp)).continuousAt
    exact (((d.clm_apply continuousAt_const).clm_apply continuousAt_const).sub
      ((d.clm_apply continuousAt_const).clm_apply continuousAt_const)).continuousWithinAt
  have im (x : S) (hx : x ∈ D) : c a R x ∈ closedBall a R := by
    rw [mem_closedBall, c, dist_eq_norm, add_sub_cancel_left, norm_mul, lengthUnit, mul_one,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hr.le hx.1.1)]
    exact mul_le_of_le_one_right hr.le hx.1.2
  have h (v : S) (x : S) (hx : x ∈ D) : ContDiffAt ℝ ∞ (pull W (c a R) v) x :=
    ((hw _ (im x hx)).comp x (cs a R).contDiffAt).clm_apply
      (((cs a R).contDiffAt.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const)
  have hi (v w : S) : Integrable (fun x => fderiv ℝ (pull W (c a R) v) x w)
      ((volume.restrict J).prod (volume.restrict J)) := by
    rw [Measure.prod_restrict]
    apply ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    exact fun x hx => (((h v x hx).fderiv_right (m := 1) (by simp)).continuousAt.clm_apply
      continuousAt_const).continuousWithinAt
  simp only [(gamma a R _).deriv]
  change (∫ s in Icc 0 (2*π), boundary W a R s) = _
  rw [polar a R hr _ hcurl, ← edges, ← square _ _ (h e) (h b)]
  refine (integral_integral_sub (hi b e) (hi e b)).symm.trans ?_
  apply setIntegral_congr_fun measurableSet_Icc
  intro r hr'
  apply setIntegral_congr_fun measurableSet_Icc
  intro s hs
  have hz := hw _ (im (r,s) ⟨hr',hs⟩)
  have hc : ContDiffAt ℝ ∞ (c a R) (r,s) := (cs a R).contDiffAt
  dsimp only
  rw [differentiation _ _ _ b e hz hc, differentiation _ _ _ e b hz hc,
    hc.isSymmSndFDerivAt (by simp) e b, add_sub_add_left_eq_sub, det]
  exact congrArg (fun t => t * curl W (c a R (r,s))) (jac a R r s)

end Arche.Lessons.Forms.Green
