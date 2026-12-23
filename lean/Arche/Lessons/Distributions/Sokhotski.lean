import Arche.Lessons.Distributions.PrincipalValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
open Set Filter TopologicalSpace MeasureTheory
open scoped Topology ContDiff
open Arche.Lessons.Distributions.Partial Arche.Lessons.Distributions.TestFunctions
open Arche.Lessons.Distributions.Shared
open Arche.Lessons.Distributions.PrincipalValue
namespace Arche.Lessons.Distributions.Sokhotski

lemma sq_pos {ε : ℝ} (hε : 0 < ε) (x : ℝ) : 0 < x ^ 2 + ε ^ 2 := by positivity

/-- The real part `x/(x² + ε²)`. -/
noncomputable def re (ε x : ℝ) : ℝ := x / (x ^ 2 + ε ^ 2)
/-- The narrow peak `ε/(x² + ε²)`. -/
noncomputable def im (ε x : ℝ) : ℝ := ε / (x ^ 2 + ε ^ 2)

lemma den_cont (ε : ℝ) : Continuous fun x : ℝ => x ^ 2 + ε ^ 2 :=
  (continuous_pow 2).add continuous_const
lemma re_cont {ε : ℝ} (hε : 0 < ε) : Continuous (re ε) :=
  continuous_id.div (den_cont ε) fun x => (sq_pos hε x).ne'
lemma im_cont {ε : ℝ} (hε : 0 < ε) : Continuous (im ε) :=
  continuous_const.div (den_cont ε) fun x => (sq_pos hε x).ne'

lemma ne_zero {ε : ℝ} (hε : ε ≠ 0) (x : ℝ) : (x : ℂ) + Complex.I * ε ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp at this
  exact hε this

/-- `1/(x + iε) = x/(x² + ε²) - i ε/(x² + ε²)`, for `ε` of either sign. -/
lemma split {ε : ℝ} (hε : ε ≠ 0) (x : ℝ) :
    1 / ((x : ℂ) + Complex.I * ε) = (re ε x : ℂ) - Complex.I * (im ε x : ℂ) := by
  have h1 := ne_zero hε x
  have h2 : ((x : ℂ) ^ 2 + (ε : ℂ) ^ 2) ≠ 0 := by
    have : 0 < x ^ 2 + ε ^ 2 := by positivity
    exact_mod_cast this.ne'
  rw [re, im, div_eq_iff h1]
  push_cast
  field_simp
  linear_combination ((ε : ℂ) ^ 2) * Complex.I_sq

/-- The functions `1/(x + iε)` for `ε ≠ 0` are continuous, so they give distributions. -/
lemma locInt {ε : ℝ} (hε : ε ≠ 0) :
    LocInt (⊤ : Opens ℝ) fun x : ℝ => 1 / ((x : ℂ) + Complex.I * ε) := by
  have h1 : Continuous fun x : ℝ => (x : ℂ) + Complex.I * ε :=
    Complex.continuous_ofReal.add continuous_const
  exact locInt_of_continuousOn (continuous_const.div h1 fun x => ne_zero hε x).continuousOn

/-- Step 2, the real part. `∫ x/(x²+ε²) φ = ∫_0^∞ x²/(x²+ε²) · (φ(x) - φ(-x))/x dx → pv 1/x (φ)`. -/
theorem tendsto_re (φ : TestR) :
    Tendsto (fun ε => ∫ x, (re ε x : ℂ) * φ x) (𝓝[>] (0 : ℝ)) (𝓝 (pv φ)) := by
  let F (ε x : ℝ) : ℂ := ((x ^ 2 / (x ^ 2 + ε ^ 2) : ℝ) : ℂ) * q φ x
  have e {ε : ℝ} (hε : 0 < ε) : ∫ x, (re ε x : ℂ) * φ x = ∫ x in Ioi 0, F ε x := by
    have hi : Integrable fun x => (re ε x : ℂ) * φ x :=
      integrable_mul (locInt_of_continuousOn
        (Complex.continuous_ofReal.comp (re_cont hε)).continuousOn) φ
    have h0 : {x : ℝ | 0 < |x|} =ᵐ[volume] univ := by
      refine eventuallyEqSet_univ.2 ?_
      filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with x hx
      exact abs_pos.2 hx
    rw [← setIntegral_univ, ← setIntegral_congr_set h0, fold le_rfl hi.integrableOn]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx' : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ne_of_gt hx)
    simp only [F, re, q, neg_sq]
    push_cast
    field_simp
    ring
  have lim : Tendsto (fun ε => ∫ x in Ioi 0, F ε x) (𝓝[>] (0 : ℝ)) (𝓝 (∫ x in Ioi 0, q φ x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖q φ x‖) ?_ ?_
      (q_integrable φ).norm.integrableOn ?_
    · filter_upwards with ε
      have : Measurable fun x : ℝ => ((x ^ 2 / (x ^ 2 + ε ^ 2) : ℝ) : ℂ) :=
        Complex.measurable_ofReal.comp (by fun_prop)
      exact this.aestronglyMeasurable.mul (q_integrable φ).aestronglyMeasurable.restrict
    · -- The first factor is at most `1`.
      filter_upwards with ε
      filter_upwards with x
      have h1 : 0 ≤ x ^ 2 / (x ^ 2 + ε ^ 2) := by positivity
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h1]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (div_le_one_of_le₀ (by nlinarith [sq_nonneg ε]) (by positivity))
    · -- It tends to `1` for `x > 0`.
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx' : x ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hx)
      have h1 : Tendsto (fun ε : ℝ => x ^ 2 / (x ^ 2 + ε ^ 2)) (𝓝[>] 0) (𝓝 1) := by
        have hd : ContinuousAt (fun ε : ℝ => x ^ 2 + ε ^ 2) 0 :=
          (continuous_const.add (continuous_pow 2)).continuousAt
        have h0 : x ^ 2 + (0 : ℝ) ^ 2 ≠ 0 := by simpa using hx'
        have hc : ContinuousAt (fun ε : ℝ => x ^ 2 / (x ^ 2 + ε ^ 2)) 0 :=
          continuousAt_const.div hd h0
        have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
        simpa [hx'] using this
      have h2 := ((Complex.continuous_ofReal.tendsto 1).comp h1).mul_const (q φ x)
      simpa [F] using h2
  refine lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε using (e hε).symm

/-- Step 2, the narrow peak. `∫ ε/(x²+ε²) φ(x) dx = ∫ φ(εt)/(1+t²) dt → π φ(0)`. -/
theorem tendsto_im (φ : TestR) :
    Tendsto (fun ε => ∫ x, (im ε x : ℂ) * φ x) (𝓝[>] (0 : ℝ)) (𝓝 (Real.pi * φ 0)) := by
  let F (ε t : ℝ) : ℂ := (((1 + t ^ 2)⁻¹ : ℝ) : ℂ) * φ (ε * t)
  have e {ε : ℝ} (hε : 0 < ε) : ∫ x, (im ε x : ℂ) * φ x = ∫ t, F ε t := by
    have h := Measure.integral_comp_mul_left (fun x => (im ε x : ℂ) * φ x) ε
    have h2 : ∫ x, (im ε x : ℂ) * φ x = (ε : ℂ) * ∫ t, (im ε (ε * t) : ℂ) * φ (ε * t) := by
      have : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hε.ne'
      rw [h, abs_of_pos (inv_pos.2 hε), Complex.real_smul, ← mul_assoc]
      push_cast
      rw [mul_inv_cancel₀ this, one_mul]
    rw [h2, ← integral_const_mul]
    congr 1; ext t
    simp only [F, ← mul_assoc]
    congr 1
    rw [im, ← Complex.ofReal_mul]
    congr 1
    have h3 := sq_pos hε (ε * t)
    have h4 : 0 < 1 + t ^ 2 := by positivity
    field_simp
    ring
  have hπ : ∫ t : ℝ, (((1 + t ^ 2)⁻¹ : ℝ) : ℂ) * φ 0 = Real.pi * φ 0 := by
    rw [integral_mul_const, integral_complex_ofReal, integral_univ_inv_one_add_sq]
  rw [← hπ]
  have lim : Tendsto (fun ε => ∫ t, F ε t) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ t : ℝ, (((1 + t ^ 2)⁻¹ : ℝ) : ℂ) * φ 0)) := by
    have hc := φ.smooth.continuous
    have hinv : Continuous fun t : ℝ => (((1 + t ^ 2)⁻¹ : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp
        ((continuous_const.add (continuous_pow 2)).inv₀ fun t => (by positivity : (0 : ℝ) < 1 + t ^ 2).ne')
    refine tendsto_integral_filter_of_dominated_convergence
      (fun t => (1 + t ^ 2)⁻¹ * cnorm 0 φ) ?_ ?_ (integrable_inv_one_add_sq.mul_const _) ?_
    · exact .of_forall fun ε => (hinv.mul (hc.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
    · refine .of_forall fun ε => .of_forall fun t => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (apply_le φ 0 _) (by positivity)
    · refine .of_forall fun t => Tendsto.const_mul _ ?_
      have : Continuous fun ε : ℝ => φ (ε * t) := hc.comp (continuous_id.mul continuous_const)
      simpa using (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  refine lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε using (e hε).symm

/-- The integrals against `1/(x + iε)` and `1/(x - iε)`. -/
lemma split_integral {ε : ℝ} (hε : 0 < ε) (φ : TestR) :
    (∫ x : ℝ, 1 / ((x : ℂ) + Complex.I * ε) * φ x =
      (∫ x, (re ε x : ℂ) * φ x) - Complex.I * ∫ x, (im ε x : ℂ) * φ x) ∧
    ∫ x : ℝ, 1 / ((x : ℂ) + Complex.I * (-ε : ℝ)) * φ x =
      (∫ x, (re ε x : ℂ) * φ x) + Complex.I * ∫ x, (im ε x : ℂ) * φ x := by
  have i1 : Integrable fun x => (re ε x : ℂ) * φ x := integrable_mul (locInt_of_continuousOn
    (Complex.continuous_ofReal.comp (re_cont hε)).continuousOn) φ
  have i2 : Integrable fun x => (im ε x : ℂ) * φ x := integrable_mul (locInt_of_continuousOn
    (Complex.continuous_ofReal.comp (im_cont hε)).continuousOn) φ
  constructor
  · rw [← integral_const_mul, ← integral_sub i1 (i2.const_mul _)]
    congr 1; ext x; rw [split hε.ne']; ring
  · rw [← integral_const_mul, ← integral_add i1 (i2.const_mul _)]
    congr 1; ext x
    rw [split (neg_ne_zero.2 hε.ne'), re, re, im, im, neg_sq, neg_div]; push_cast; ring

/-- `ana.distributions.principal-value.proof`.
(a) The limits `lim_{ε→0} ∫_{|x|>ε} φ(x)/x dx` exist and define a distribution `pv 1/x` on `ℝ`. It is
the derivative of the function `log|x|`, and `x · pv 1/x = 1`.
(b) For `ε → 0`, `ε > 0`, the functions `1/(x + iε)` and `1/(x - iε)` converge as distributions to
`pv 1/x - iπ δ` and to `pv 1/x + iπ δ`. -/
theorem principal_value :
    ((∀ φ : TestR, Tendsto (fun ε => ∫ x in {x : ℝ | ε < |x|}, φ x / x) (𝓝[>] (0 : ℝ))
        (𝓝 (pv φ))) ∧
      dD 0 (ofFun (fun x : ℝ => (Real.log |x| : ℂ)) log_locInt) = pv ∧
      mD (fun x : ℝ => (x : ℂ)) id_smooth pv = ofFun (fun _ => 1) one_locInt) ∧
    Conv (comap ((↑) : Ioi (0 : ℝ) → ℝ) (𝓝 0))
      (fun ε => ofFun (fun x : ℝ => 1 / ((x : ℂ) + Complex.I * ((ε : ℝ) : ℂ)))
        (locInt (ne_of_gt ε.2))) (pv - (Complex.I * Real.pi) • delta 0) ∧
    Conv (comap ((↑) : Ioi (0 : ℝ) → ℝ) (𝓝 0))
      (fun ε => ofFun (fun x : ℝ => 1 / ((x : ℂ) + Complex.I * ((-(ε : ℝ) : ℝ) : ℂ)))
        (locInt (neg_ne_zero.2 (ne_of_gt ε.2)))) (pv + (Complex.I * Real.pi) • delta 0) := by
  have hv : Tendsto ((↑) : Ioi (0 : ℝ) → ℝ) (comap ((↑) : Ioi (0 : ℝ) → ℝ) (𝓝 0)) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_comap, .of_forall fun ε => ε.2⟩
  refine ⟨⟨tendsto_pv, deriv_log, x_mul_pv⟩, fun φ => ?_, fun φ => ?_⟩
  · have h := ((tendsto_re φ).comp hv).sub (((tendsto_im φ).comp hv).const_mul Complex.I)
    rw [Distr.sub_apply, Distr.smul_apply, delta_apply, mul_assoc]
    refine h.congr fun ε => ?_
    rw [ofFun_eq]; exact (split_integral ε.2 φ).1.symm
  · have h := ((tendsto_re φ).comp hv).add (((tendsto_im φ).comp hv).const_mul Complex.I)
    rw [Distr.add_apply, Distr.smul_apply, delta_apply, mul_assoc]
    refine h.congr fun ε => ?_
    rw [ofFun_eq]; exact (split_integral ε.2 φ).2.symm

end Arche.Lessons.Distributions.Sokhotski
