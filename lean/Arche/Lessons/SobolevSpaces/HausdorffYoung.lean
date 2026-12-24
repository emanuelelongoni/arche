import Arche.Lessons.SobolevSpaces.RieszThorin
import Arche.Lessons.Transform.Plancherel

open MeasureTheory Set Filter Topology FourierTransform
open scoped ENNReal NNReal Real
noncomputable section
namespace Arche.Lessons.SobolevSpaces.HausdorffYoung

/-- The Fourier transform of an integrable function is continuous. -/
lemma continuous_transform {f : ℝ → ℂ} (hf : Integrable f) : Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (by fun_prop : Continuous fun p : ℝ × ℝ => innerₗ ℝ p.1 p.2) hf

/-- Plancherel's theorem for functions that are integrable and square integrable. -/
lemma plancherel {f : ℝ → ℂ} (h1 : Integrable f) (h2 : MemLp f 2 volume) :
    eLpNorm (𝓕 f) 2 volume = eLpNorm f 2 volume := by
  obtain ⟨F, -, -, -, norm, agree⟩ := Transform.Plancherel.extension
  have := norm (h2.toLp f)
  rw [Lp.norm_def, Lp.norm_def, ENNReal.toReal_eq_toReal_iff' (Lp.eLpNorm_ne_top _) (Lp.eLpNorm_ne_top _),
    eLpNorm_congr_ae (agree f h1 h2), eLpNorm_congr_ae h2.coeFn_toLp] at this
  exact this

/-- The trivial bound. -/
lemma trivial_bound {f : ℝ → ℂ} (h1 : Integrable f) :
    eLpNorm (𝓕 f) ∞ volume ≤ eLpNorm f 1 volume := by
  rw [eLpNorm_exponent_top (continuous_transform h1).aestronglyMeasurable]
  refine (eLpNormEssSup_le_of_ae_bound (.of_forall
    (Real.norm_fourier_le_integral_norm f))).trans_eq ?_
  rw [eLpNorm_one_eq_lintegral_eNorm h1.aestronglyMeasurable, ofReal_integral_norm_eq_lintegral_eNorm h1]

lemma linear : RieszThorin.IsLinear (volume : Measure ℝ) (volume : Measure ℝ)
    (fun f : SimpleFunc ℝ ℂ => 𝓕 (f : ℝ → ℂ)) where
  add f g hf hg := .of_forall fun x => by
    have := congrFun (VectorFourier.fourierIntegral_add Real.continuous_fourierChar
      (by fun_prop : Continuous fun p : ℝ × ℝ => innerₗ ℝ p.1 p.2) hf.integrable hg.integrable) x
    exact this
  smul c f _ := .of_forall fun x =>
    congrFun (VectorFourier.fourierIntegral_const_smul Real.fourierChar volume (innerₗ ℝ) f c) x

/-- Step 1: the inequality for exponents between `1` and `2`. -/
theorem inequality {p p' : ℝ≥0∞} (h1 : 1 ≤ p) (h2 : p ≤ 2) [hpp : ENNReal.HolderConjugate p p']
    (f : SimpleFunc ℝ ℂ) (hf : f.FinMeasSupp volume) :
    eLpNorm (𝓕 (f : ℝ → ℂ)) p' volume ≤ eLpNorm f p volume := by
  have corner1 (f : SimpleFunc ℝ ℂ) (hf : f.FinMeasSupp volume) :
      eLpNorm (𝓕 (f : ℝ → ℂ)) ∞ volume ≤ eLpNorm f 1 volume := trivial_bound hf.integrable
  have corner2 (f : SimpleFunc ℝ ℂ) (hf : f.FinMeasSupp volume) :
      eLpNorm (𝓕 (f : ℝ → ℂ)) 2 volume ≤ eLpNorm f 2 volume :=
    (plancherel hf.integrable (RieszThorin.fin_memLp hf 2)).le
  rcases h1.eq_or_lt with rfl | h1
  · have : p' = ∞ := (ENNReal.HolderConjugate.eq_top_iff_eq_one p' 1).mpr rfl
    exact this ▸ corner1 f hf
  rcases h2.eq_or_lt with rfl | h2
  · have : p' = 2 := (ENNReal.HolderConjugate.unique 2 p' 2)
    exact this ▸ corner2 f hf
  -- `1/p' = θ/2`
  have pt : p ≠ ∞ := h2.ne_top
  have p0 : p ≠ 0 := (zero_lt_one.trans h1).ne'
  set r := p.toReal
  have r1 : 1 < r := by simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top pt).mpr h1
  have r2 : r < 2 := by simpa using (ENNReal.toReal_lt_toReal pt ENNReal.ofNat_ne_top).mpr h2
  have pr : p⁻¹ = ENNReal.ofReal r⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos (by linarith), ENNReal.ofReal_toReal pt]
  let θ := 2 * (1 - r⁻¹)
  have ri : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ r1
  have ri' : 1 / 2 < r⁻¹ := by rw [← one_div]; exact one_div_lt_one_div_of_lt (by linarith) r2
  have hθ : 0 < θ := by simp only [θ]; linarith
  have hθ' : θ < 1 := by simp only [θ]; linarith
  have half : (2:ℝ≥0∞)⁻¹ = ENNReal.ofReal (1/2) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; simp
  have e1 : p⁻¹ = ENNReal.ofReal (1 - θ) * 1⁻¹ + ENNReal.ofReal θ * 2⁻¹ := by
    rw [inv_one, mul_one, half, ← ENNReal.ofReal_mul hθ.le,
      ← ENNReal.ofReal_add (by linarith) (by positivity), pr]
    congr 1; simp only [θ]; ring
  have e2 : p'⁻¹ = ENNReal.ofReal (1 - θ) * ∞⁻¹ + ENNReal.ofReal θ * 2⁻¹ := by
    rw [ENNReal.inv_top, mul_zero, zero_add, half, ← ENNReal.ofReal_mul hθ.le,
      ← ENNReal.HolderConjugate.one_sub_inv p p', pr, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub _ (by positivity)]
    congr 1; simp only [θ]; ring
  have := RieszThorin.riesz_thorin linear
    (fun f hf => (continuous_transform hf.integrable).aestronglyMeasurable)
    le_rfl (by norm_num) le_top (by norm_num) one_pos one_pos
    (fun f hf => by simpa using corner1 f hf) (fun f hf => by simpa using corner2 f hf)
    hθ hθ' e1 e2 f hf
  simpa using this

/-! ### Step 2: Gaussian functions -/

/-- `f_s(x) = exp(-π (1 + i s) x²)`. -/
def gauss (s x : ℝ) : ℂ := Complex.exp (-π * (1 + s * Complex.I) * x ^ 2)

lemma gauss_norm (s x : ℝ) : ‖gauss s x‖ = Real.exp (-π * x ^ 2) := by
  rw [gauss, Complex.norm_exp]
  congr 1
  have : -(π:ℂ) * (1 + s * Complex.I) * x ^ 2 =
    ((-π * x ^ 2 : ℝ) : ℂ) + ((-π * s * x ^ 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [this, Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re, Complex.I_re, mul_zero, add_zero]

lemma gauss_transform (s t : ℝ) :
    ‖𝓕 (gauss s) t‖ = (1 + s ^ 2) ^ (-(1 / 4) : ℝ) * Real.exp (-π / (1 + s ^ 2) * t ^ 2) := by
  set b : ℂ := 1 + s * Complex.I
  have hb : 0 < b.re := by simp [b]
  have b0 : b ≠ 0 := fun h => by simp [h] at hb
  have nb : Complex.normSq b = 1 + s ^ 2 := by simp [b, Complex.normSq_apply, sq]
  have : 𝓕 (gauss s) t = 1 / b ^ (1 / 2 : ℂ) * Complex.exp (-π / b * t ^ 2) :=
    congrFun (fourier_gaussian_pi hb) t
  rw [this, norm_mul, norm_div, norm_one, Complex.norm_exp]
  congr 1
  · rw [Complex.norm_cpow_of_ne_zero b0]
    have : ‖b‖ = (1 + s ^ 2) ^ (1 / 2 : ℝ) := by rw [← nb, ← Real.sqrt_eq_rpow]; rfl
    rw [this, ← Real.rpow_mul (by positivity)]
    simp only [one_div, Complex.inv_re, Complex.inv_im, Complex.re_ofNat, Complex.im_ofNat]
    norm_num
    rw [Real.rpow_neg (by positivity)]
  · congr 1
    have : -(π:ℂ) / b * t ^ 2 = ((-π * t ^ 2 : ℝ) : ℂ) * b⁻¹ := by push_cast; field_simp
    rw [this, Complex.re_ofReal_mul, Complex.inv_re, nb]
    simp only [b, Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im]
    ring

/-- The norm of the transform, for a finite exponent `r`. -/
lemma gauss_integral (s : ℝ) {r : ℝ} (hr : 0 < r) :
    ∫⁻ t, ‖𝓕 (gauss s) t‖ₑ ^ r = ENNReal.ofReal ((1 + s ^ 2) ^ (1 / 2 - r / 4) * r ^ (-(1/2) : ℝ)) := by
  have p0 : 0 < 1 + s ^ 2 := by positivity
  have hb : 0 < r * (π / (1 + s ^ 2)) := by positivity
  have e (t : ℝ) : ‖𝓕 (gauss s) t‖ₑ ^ r = ENNReal.ofReal ((1 + s ^ 2) ^ (-(r / 4)) *
      Real.exp (-(r * (π / (1 + s ^ 2))) * t ^ 2)) := by
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr.le, gauss_transform,
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul p0.le, ← Real.exp_mul]
    congr 3 <;> ring
  simp only [e]
  rw [← ofReal_integral_eq_lintegral_ofReal ((integrable_exp_neg_mul_sq hb).const_mul _)
    (.of_forall fun t => by positivity), integral_const_mul, integral_gaussian]
  congr 1
  have : π / (r * (π / (1 + s ^ 2))) = (1 + s ^ 2) * r⁻¹ := by field_simp
  rw [this, Real.sqrt_eq_rpow, Real.mul_rpow p0.le (by positivity), ← mul_assoc, ← Real.rpow_add p0,
    Real.inv_rpow hr.le, Real.rpow_neg hr.le]
  congr 2; ring

lemma gauss_measurable (s : ℝ) : Measurable (gauss s) := by
  have : Continuous (gauss s) := by unfold gauss; fun_prop
  exact this.measurable

lemma gauss_integrable (s : ℝ) : Integrable (gauss s) :=
  (integrable_exp_neg_mul_sq Real.pi_pos).mono' (gauss_measurable s).aestronglyMeasurable
    (.of_forall fun x => (gauss_norm s x).le)

/-- A function with finitely many values that is zero outside of `[-j, j]`, close to `f_s`. -/
def approx (s : ℝ) (j : ℕ) : SimpleFunc ℝ ℂ :=
  RieszThorin.rounded j (φ := (Icc (-j : ℝ) j).indicator (gauss s))
    ((gauss_measurable s).indicator measurableSet_Icc) (R := 1) fun x => by
      by_cases h : x ∈ Icc (-j : ℝ) j
      · rw [indicator_of_mem h, gauss_norm, Real.exp_le_one_iff]
        nlinarith [Real.pi_pos, sq_nonneg x]
      · rw [indicator_of_notMem h, norm_zero]; exact zero_le_one

lemma approx_le (s : ℝ) (j : ℕ) (x : ℝ) : ‖approx s j x‖ ≤ ‖gauss s x‖ := by
  refine (RieszThorin.tr_norm j _).trans ?_
  exact norm_indicator_le_norm_self _ _

lemma approx_fin (s : ℝ) (j : ℕ) : (approx s j).FinMeasSupp volume := by
  refine lt_of_le_of_lt (measure_mono fun x hx => ?_) (measure_Icc_lt_top (a := (-j : ℝ)) (b := j))
  by_contra h
  refine hx ?_
  have := RieszThorin.tr_norm j ((Icc (-j : ℝ) j).indicator (gauss s) x)
  rw [indicator_of_notMem h, norm_zero] at this
  change RieszThorin.tr j ((Icc (-j : ℝ) j).indicator (gauss s) x) = 0
  rw [indicator_of_notMem h]
  exact norm_le_zero_iff.mp this

lemma approx_tendsto (s x : ℝ) : Tendsto (fun j => approx s j x) atTop (𝓝 (gauss s x)) := by
  refine (RieszThorin.tr_tendsto (gauss s x)).congr' ?_
  obtain ⟨N, hN⟩ := exists_nat_ge |x|
  filter_upwards [eventually_ge_atTop N] with j hj
  have : x ∈ Icc (-j : ℝ) j := abs_le.mp (hN.trans (Nat.cast_le.mpr hj))
  change _ = RieszThorin.tr j ((Icc (-j : ℝ) j).indicator (gauss s) x)
  rw [indicator_of_mem this]

/-- By dominated convergence the transforms converge, too. -/
lemma approx_transform (s t : ℝ) :
    Tendsto (fun j => 𝓕 (approx s j : ℝ → ℂ) t) atTop (𝓝 (𝓕 (gauss s) t)) := by
  simp only [Real.fourier_real_eq]
  refine tendsto_integral_of_dominated_convergence (fun x => ‖gauss s x‖)
    (fun j => ?_) (gauss_integrable s).norm (fun j => .of_forall fun x => ?_)
    (.of_forall fun x => (approx_tendsto s x).const_smul _)
  · exact Continuous.aestronglyMeasurable (by fun_prop) |>.smul (approx s j).aestronglyMeasurable
  · rw [Circle.norm_smul]; exact approx_le s j x

/-- Step 2: there is no constant for an exponent greater than `2`, and `p = ∞` is allowed. -/
theorem no_constant {p p' : ℝ≥0∞} (h : 2 < p) [hpp : ENNReal.HolderConjugate p p'] :
    ¬ ∃ C : ℝ≥0, ∀ f : SimpleFunc ℝ ℂ, f.FinMeasSupp volume →
      eLpNorm (𝓕 (f : ℝ → ℂ)) p' volume ≤ C * eLpNorm f p volume := by
  rintro ⟨C, hC⟩
  have p0 : p ≠ 0 := (zero_le.trans_lt h).ne'
  have q0 : p' ≠ 0 := ENNReal.HolderConjugate.ne_zero p' p
  have pi : p⁻¹ < 2⁻¹ := ENNReal.inv_lt_inv.mpr h
  have qi : (2:ℝ≥0∞)⁻¹ < p'⁻¹ := by
    rw [← ENNReal.HolderConjugate.one_sub_inv p p', lt_tsub_iff_right]
    calc _ < (2:ℝ≥0∞)⁻¹ + 2⁻¹ := (ENNReal.add_lt_add_iff_left (by simp)).mpr pi
      _ = 1 := ENNReal.inv_two_add_inv_two
  have q2 : p' < 2 := ENNReal.inv_lt_inv.mp qi
  have qt : p' ≠ ∞ := q2.ne_top
  set r := p'.toReal
  have r0 : 0 < r := ENNReal.toReal_pos q0 qt
  have r2 : r < 2 := by simpa using (ENNReal.toReal_lt_toReal qt ENNReal.ofNat_ne_top).mpr q2
  -- the inequality passes to the Gaussian functions, by Fatou's lemma
  have pass (s : ℝ) : eLpNorm (𝓕 (gauss s)) p' volume ≤ C * eLpNorm (gauss 0) p volume := by
    refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (f := fun j => 𝓕 (approx s j : ℝ → ℂ))
      (fun j => (continuous_transform (approx_fin s j).integrable).aestronglyMeasurable) _
      (continuous_transform (gauss_integrable s)).aestronglyMeasurable
      (.of_forall (approx_transform s))).trans ?_
    refine liminf_le_of_le (by isBoundedDefault) fun b hb => ?_
    obtain ⟨j, hj⟩ := hb.exists
    refine hj.trans ((hC _ (approx_fin s j)).trans (mul_le_mul' le_rfl ?_))
    exact eLpNorm_mono (approx s j).aestronglyMeasurable fun x =>
      (approx_le s j x).trans_eq ((gauss_norm s x).trans (gauss_norm 0 x).symm)
  have fin : eLpNorm (gauss 0) p volume ≠ ∞ := by
    have le1 (x : ℝ) : ‖gauss 0 x‖ ≤ 1 := by
      rw [gauss_norm, Real.exp_le_one_iff]; nlinarith [Real.pi_pos, sq_nonneg x]
    have m := (gauss_measurable 0).aestronglyMeasurable (μ := volume)
    rcases eq_or_ne p ∞ with rfl | pt
    · exact (memLp_top_of_bound m 1 (.of_forall le1)).eLpNorm_ne_top
    · have p1 : 1 ≤ p.toReal := by
        simpa using ENNReal.toReal_mono pt ((by norm_num : (1:ℝ≥0∞) ≤ 2).trans h.le)
      refine ((integrable_norm_rpow_iff m p0 pt).mp ?_).eLpNorm_ne_top
      refine (gauss_integrable 0).norm.mono' (m.norm.aemeasurable.pow_const _).aestronglyMeasurable
        (.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact (Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) (le1 x) zero_le_one p1).trans_eq
        (Real.rpow_one _)
  -- but the norms of the transforms tend to infinity
  let D := (C * eLpNorm (gauss 0) p volume) ^ r
  have Dt : D ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg r0.le (ENNReal.mul_ne_top ENNReal.coe_ne_top fin)
  have bound (s : ℝ) : (1 + s ^ 2) ^ (1 / 2 - r / 4) * r ^ (-(1/2) : ℝ) ≤ D.toReal := by
    rw [← ENNReal.ofReal_le_iff_le_toReal Dt, ← gauss_integral s r0]
    have := ENNReal.rpow_le_rpow (pass s) r0.le
    rwa [eLpNorm_eq_lintegral_rpow_eNorm_toReal q0 qt
      (continuous_transform (gauss_integrable s)).aestronglyMeasurable, ← ENNReal.rpow_mul,
      one_div_mul_cancel r0.ne', ENNReal.rpow_one] at this
  have lim : Tendsto (fun s : ℝ => (1 + s ^ 2) ^ (1 / 2 - r / 4) * r ^ (-(1/2) : ℝ)) atTop atTop := by
    refine Tendsto.atTop_mul_const (by positivity) ((tendsto_rpow_atTop (by linarith)).comp ?_)
    exact tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop two_ne_zero)
  obtain ⟨s, hs⟩ := (lim.eventually_gt_atTop D.toReal).exists
  exact absurd (bound s) (not_le.mpr hs)

/-- x.ana.sobolev.hausdorff-young.solution. Both parts of the problem. -/
theorem hausdorff_young :
    (∀ p p' : ℝ≥0∞, 1 ≤ p → p ≤ 2 → p⁻¹ + p'⁻¹ = 1 → ∀ f : SimpleFunc ℝ ℂ, f.FinMeasSupp volume →
      eLpNorm (𝓕 (f : ℝ → ℂ)) p' volume ≤ eLpNorm f p volume) ∧
    (∀ p p' : ℝ≥0∞, 2 < p → p⁻¹ + p'⁻¹ = 1 → ¬ ∃ C : ℝ≥0, ∀ f : SimpleFunc ℝ ℂ,
      f.FinMeasSupp volume → eLpNorm (𝓕 (f : ℝ → ℂ)) p' volume ≤ C * eLpNorm f p volume) :=
  ⟨fun _ _ h1 h2 h => have := ENNReal.holderConjugate_iff.mpr h; inequality h1 h2,
    fun _ _ h1 h => have := ENNReal.holderConjugate_iff.mpr h; no_constant h1⟩

end Arche.Lessons.SobolevSpaces.HausdorffYoung
