import Arche.Lessons.Potential.Conjugate
open MeasureTheory Set Filter Complex
open Arche.Lessons.Potential.Conjugate
open scoped Topology Real
noncomputable section
namespace Arche.Lessons.Potential.FalseConjugate

/-- `u(z) = ln |z|`. -/
def u (z : ℂ) : ℝ := Real.log ‖z‖
/-- The plane without the origin. -/
def P : Set ℂ := {0}ᶜ

lemma openP : IsOpen P := isOpen_compl_singleton
lemma connP : IsConnected P :=
  isConnected_compl_singleton_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num) 0

/-- The partial derivatives are `x/(x²+y²)` and `y/(x²+y²)`. -/
lemma partials {z : ℂ} (hz : z ≠ 0) :
    dx u z = z.re / normSq z ∧ dy u z = z.im / normSq z := by
  have e : u = fun w : ℂ => 1/2 * Real.log (w.re^2 + w.im^2) := by
    funext w
    unfold u
    rw [Complex.norm_def,Real.log_sqrt (normSq_nonneg w),normSq_apply]
    ring_nf
  have p : z.re^2 + z.im^2 ≠ 0 := by
    have := (normSq_pos.mpr hz).ne'
    rwa [normSq_apply,← pow_two,← pow_two] at this
  have d := (((reCLM.hasFDerivAt (x := z)).pow 2).add ((imCLM.hasFDerivAt (x := z)).pow 2)).log p
    |>.const_mul (1/2)
  have d' : HasFDerivAt u _ z := e ▸ d
  unfold dx dy
  rw [d'.fderiv,normSq_apply,← pow_two,← pow_two]
  constructor <;> simp <;> field_simp

/-- `∂u/∂x - i ∂u/∂y = 1/z`. -/
lemma gradInv {z : ℂ} (hz : z ≠ 0) : grad u z = z⁻¹ := by
  obtain ⟨a,b⟩ := partials hz
  unfold grad
  rw [a,b]
  apply Complex.ext <;> simp [inv_re,inv_im,neg_div]

/-- The function is harmonic. -/
theorem harmonic : Harmonic P u := by
  intro z hz
  have hz : z ≠ 0 := hz
  refine ⟨(contDiffAt_norm ℝ hz).log (norm_ne_zero_iff.mpr hz),?_⟩
  have near : ∀ᶠ w in 𝓝 z, w ≠ 0 := openP.mem_nhds hz
  have ex : dx u =ᶠ[𝓝 z] fun w => (w⁻¹).re := by
    filter_upwards [near] with w hw
    rw [(partials hw).1,inv_re]
  have ey : dy u =ᶠ[𝓝 z] fun w => -(w⁻¹).im := by
    filter_upwards [near] with w hw
    rw [(partials hw).2,inv_im,neg_div,neg_neg]
  have d := (hasDerivAt_inv hz).hasFDerivAt.restrictScalars ℝ
  have a : fderiv ℝ (fun w : ℂ => (w⁻¹).re) z = _ := (reCLM.hasFDerivAt.comp z d).fderiv
  have b : fderiv ℝ (fun w : ℂ => -(w⁻¹).im) z = _ := (imCLM.hasFDerivAt.comp z d).neg.fderiv
  unfold dx at ex ⊢
  unfold dy at ey ⊢
  rw [ex.fderiv_eq,ey.fderiv_eq,a,b]
  simp

/-- The unit circle, run through once. -/
def circle (s : ℝ) : ℂ := circleMap 0 1 s

lemma circlePath : IsPath P circle 0 (2 * π) where
  le := by positivity
  cont := (continuous_circleMap 0 1).continuousOn
  maps s _ := circleMap_ne_center one_ne_zero
  pieces := by
    refine ⟨1,fun k => if k = 0 then 0 else 2 * π,?_,by simp,by simp,fun k _ =>
      (contDiff_circleMap 0 1).contDiffOn⟩
    refine monotone_nat_of_le_succ fun k => ?_
    by_cases h : k = 0
    · simp [h]; positivity
    · simp [h]

lemma circleClosed : circle 0 = circle (2 * π) := by simp [circle,circleMap]

/-- The integral of `1/z` over the unit circle is `2πi`. -/
lemma integral : ∫ s in (0:ℝ)..2 * π, grad u (circle s) * deriv circle s = 2 * π * I := by
  rw [← circleIntegral.integral_sub_center_inv 0 (one_ne_zero (α := ℝ))]
  refine intervalIntegral.integral_congr fun s _ => ?_
  change grad u (circle s) * deriv circle s = deriv circle s • (circle s - 0)⁻¹
  rw [gradInv (show circle s ≠ 0 from circleMap_ne_center one_ne_zero),sub_zero,smul_eq_mul,mul_comm]

/-- The logarithm of the absolute value is not a real part in the plane without the origin. -/
theorem notReal : ¬ RealPart P u := by
  rintro ⟨f,df,rf⟩
  have d := (primitiveIff openP connP harmonic df).mpr ⟨0,fun z hz => sub_eq_zero.mpr (rf z hz)⟩
  have q := (along circlePath (gradCont harmonic) (F := f) fun z hz =>
    d z hz ▸ (df.differentiableAt (openP.mem_nhds hz)).hasDerivAt).2
  rw [integral,circleClosed,sub_self] at q
  exact two_pi_I_ne_zero q

/-- The period on the unit circle is `2π`. -/
theorem periodCircle : period u circle 0 (2 * π) = 2 * π := by
  have i : IntervalIntegrable (fun s => grad u (circle s) * deriv circle s) volume 0 (2 * π) := by
    refine ContinuousOn.intervalIntegrable ?_
    exact ((gradCont harmonic).comp (continuous_circleMap 0 1).continuousOn
      fun s _ => circleMap_ne_center one_ne_zero).mul
      ((contDiff_circleMap 0 1).continuous_deriv le_rfl).continuousOn
  rw [← imPeriod i,integral]
  simp

/-- The set of all `z` that are not real numbers `≤ 0`. -/
def slit : Set ℂ := {z | ¬ ∃ r : ℝ, r ≤ 0 ∧ z = r}

lemma slitEq : slit = slitPlane := by
  ext z
  rw [mem_slitPlane_iff,← not_iff_not]
  simp only [slit,mem_ofPred_eq,not_not,not_or,not_lt]
  constructor
  · rintro ⟨r,h,rfl⟩
    simpa using h
  · rintro ⟨a,b⟩
    exact ⟨z.re,a,Complex.ext rfl (by simpa using b)⟩

lemma slitSimply : IsSimplyConnected slit := by
  rw [slitEq]
  have : ContractibleSpace slitPlane := starConvex_one_slitPlane.contractibleSpace ⟨1,one_mem_slitPlane⟩
  exact (inferInstance : SimplyConnectedSpace slitPlane)

/-- ana.potential.false-conjugate.witness. The claim is false; the period of the counterexample on
the unit circle; and the principal value of the logarithm in the slit plane. -/
theorem falseConjugate :
    (¬ ∀ (U : Set ℂ) (v : ℂ → ℝ), IsOpen U → IsConnected U → Harmonic U v →
      ∃ f : ℂ → ℂ, DifferentiableOn ℂ f U ∧ ∀ z ∈ U, (f z).re = v z) ∧
    (IsOpen P ∧ IsConnected P ∧ Harmonic P u ∧ ¬ RealPart P u) ∧
    (IsPath P circle 0 (2 * π) ∧ circle 0 = circle (2 * π) ∧ period u circle 0 (2 * π) = 2 * π) ∧
    (IsOpen slit ∧ IsSimplyConnected slit ∧ DifferentiableOn ℂ Complex.log slit ∧
      ∀ z ∈ slit, (Complex.log z).re = u z) := by
  refine ⟨fun h => notReal (h P u openP connP harmonic),⟨openP,connP,harmonic,notReal⟩,
    ⟨circlePath,circleClosed,periodCircle⟩,slitEq ▸ isOpen_slitPlane,slitSimply,?_,
    fun z _ => log_re z⟩
  rw [slitEq]
  exact fun z hz => (differentiableAt_log hz).differentiableWithinAt

end Arche.Lessons.Potential.FalseConjugate
