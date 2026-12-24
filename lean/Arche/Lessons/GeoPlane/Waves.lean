import Arche.Lessons.GeoPlane.Tones
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Not too many tones: the Fourier transform (Step 2 of geo.drums.weyl.proof). -/

noncomputable section
namespace Arche.Lessons.GeoPlane.Waves
open MeasureTheory Filter Set Shared Tones Module Real
open scoped Topology ENNReal RealInnerProductSpace ContDiff FourierTransform SchwartzMap LineDeriv

variable {Ω : Set E}

/-- The weight `(t - |2πξ|²)₊`. -/
def weight (t : ℝ) (ξ : E) : ℝ := max 0 (t - (2*π*‖ξ‖)^2)

lemma weight_nonneg (t : ℝ) (ξ : E) : 0 ≤ weight t ξ := le_max_left _ _
lemma weight_cont (t : ℝ) : Continuous (weight t) := by unfold weight; fun_prop

lemma weight_supp (t : ℝ) : HasCompactSupport (weight t) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:E) (√t/(2*π))) ?_
  intro ξ h
  rw [mem_closedBall_zero_iff]
  by_contra k
  refine h (max_eq_left ?_)
  rw [not_le, div_lt_iff₀ (by positivity)] at k
  have := (Real.sqrt_lt' (by have := Real.sqrt_nonneg t; linarith)).mp k
  nlinarith

lemma weight_int (t : ℝ) : Integrable (weight t) :=
  (weight_cont t).integrable_of_hasCompactSupport (weight_supp t)

/-- `∫ (t - |2πξ|²)₊ dξ = t²/(8π)`, in polar coordinates. -/
lemma weight_integral {t : ℝ} (ht : 0 < t) : ∫ ξ, weight t ξ = t^2/(8*π) := by
  have pp := pi_pos
  let R := √t/(2*π)
  have hR : 0 < R := by have := Real.sqrt_pos.mpr ht; positivity
  have R2 : (2*π)^2*R^2 = t := by simp only [R]; rw [div_pow, Real.sq_sqrt ht.le]; field_simp
  have h := integral_fun_norm_addHaar (volume : Measure E) (fun r : ℝ => max 0 (t - (2*π*r)^2))
  refine h.trans ?_
  have v : volume.real (Metric.ball (0:E) 1) = π := by
    rw [measureReal_def, EuclideanSpace.volume_ball_fin_two]; simp [pp.le]
  have s : ∫ r in Ioi (0:ℝ), r^(finrank ℝ E - 1) • max 0 (t - (2*π*r)^2) =
      ∫ r in Ioc 0 R, r * (t - (2*π*r)^2) := by
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (Ioc_subset_Ioi_self : Ioc 0 R ⊆ Ioi 0)]
    · refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
      have : (2*π*r)^2 ≤ t := by
        rw [← R2, mul_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.1.le hr.2 2) (by positivity)
      simp [max_eq_right (sub_nonneg.mpr this)]
    · intro r hr
      have : R < r := not_le.mp fun k => hr.2 ⟨hr.1, k⟩
      have : t ≤ (2*π*r)^2 := by
        rw [← R2, mul_pow _ r]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR.le this.le 2) (by positivity)
      simp [max_eq_left (sub_nonpos.mpr this)]
  have e : ∀ r : ℝ, r * (t - (2*π*r)^2) = t * r - (2*π)^2 * r^3 := fun r => by ring
  rw [v, s, ← intervalIntegral.integral_of_le hR.le]
  simp_rw [e]
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_id, integral_pow]
  simp only [finrank_euclideanSpace, Fintype.card_fin, nsmul_eq_mul, smul_eq_mul]
  have R4 : (2*π)^2*R^4 = t*R^2 := by rw [← R2]; ring
  have r2 : R^2 = t/(4*π^2) := by rw [eq_div_iff (by positivity), ← R2]; ring
  norm_num
  rw [mul_div_assoc', mul_div_assoc', R4, r2]; field_simp; ring

section
variable (b : Bornology.IsBounded Ω)
include b

/-- The real and the imaginary part of the wave `e^{-2πi⟨x,ξ⟩}` as elements of `L²(Ω)`. -/
lemma memLp_wave (f : ℝ → ℝ) (cf : Continuous f) (bf : ∀ t, |f t| ≤ 1) (ξ : E) :
    MemLp (fun x : E => f (2*π*⟪x, ξ⟫)) 2 (volume.restrict Ω) := by
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using b.measure_lt_top⟩
  exact MemLp.of_bound (by fun_prop : Continuous _).aestronglyMeasurable 1
    (Eventually.of_forall fun x => bf _)

def wc (ξ : E) : L2 Ω := (memLp_wave b cos continuous_cos abs_cos_le_one ξ).toLp _
def ws (ξ : E) : L2 Ω := (memLp_wave b sin continuous_sin abs_sin_le_one ξ).toLp _

/-- `|û(ξ)|²` for a real function `u` on `Ω`. -/
def trans (u : L2 Ω) (ξ : E) : ℝ := ⟪wc b ξ, u⟫^2 + ⟪ws b ξ, u⟫^2

lemma norm_part {f : ℝ → ℝ} (cf : Continuous f) (bf : ∀ t, |f t| ≤ 1) (ξ : E) :
    ‖(memLp_wave b f cf bf ξ).toLp _‖^2 = ∫ x in Ω, f (2*π*⟪x, ξ⟫)^2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_wave b f cf bf ξ).coeFn_toLp] with x a
  rw [a, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

lemma wave_norm (ξ : E) : ‖wc b ξ‖^2 + ‖ws b ξ‖^2 = volume.real Ω := by
  rw [wc, ws, norm_part b continuous_cos abs_cos_le_one, norm_part b continuous_sin abs_sin_le_one,
    ← integral_add
    ((memLp_wave b cos continuous_cos abs_cos_le_one ξ).integrable_sq)
    ((memLp_wave b sin continuous_sin abs_sin_le_one ξ).integrable_sq)]
  simp only [cos_sq_add_sin_sq]
  simp

lemma pair_eq {f : ℝ → ℝ} (cf : Continuous f) (bf : ∀ t, |f t| ≤ 1) (u : L2 Ω) (ξ : E) :
    ⟪(memLp_wave b f cf bf ξ).toLp _, u⟫ = ∫ x in Ω, f (2*π*⟪x, ξ⟫) * u x := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_wave b f cf bf ξ).coeFn_toLp] with x a
  rw [a]; exact mul_comm _ _

lemma pair_cont {f : ℝ → ℝ} (cf : Continuous f) (bf : ∀ t, |f t| ≤ 1) (u : L2 Ω) :
    Continuous fun ξ => ⟪(memLp_wave b f cf bf ξ).toLp _, u⟫ := by
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using b.measure_lt_top⟩
  simp_rw [pair_eq b cf bf u]
  refine continuous_of_dominated (bound := fun x => |u x|) (fun ξ => ?_) (fun ξ => ?_) ?_ ?_
  · exact (by fun_prop : Continuous fun x : E => f (2*π*⟪x, ξ⟫)).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable u)
  · refine Eventually.of_forall fun x => ?_
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (bf _)
  · exact ((Lp.memLp u).integrable (by norm_num)).abs
  · exact Eventually.of_forall fun x => by fun_prop

lemma trans_cont (u : L2 Ω) : Continuous (trans b u) :=
  ((pair_cont b continuous_cos abs_cos_le_one u).pow 2).add
    ((pair_cont b continuous_sin abs_sin_le_one u).pow 2)

lemma trans_int (t : ℝ) (u : L2 Ω) : Integrable fun ξ => weight t ξ * trans b u ξ :=
  ((weight_cont t).mul (trans_cont b u)).integrable_of_hasCompactSupport (weight_supp t).mul_right

lemma trans_le (u : L2 Ω) (ξ : E) : trans b u ξ ≤ volume.real Ω * ‖u‖^2 := by
  have h : ∀ v : L2 Ω, ⟪v, u⟫^2 ≤ ‖v‖^2 * ‖u‖^2 := fun v => by
    rw [← mul_pow, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
  rw [← wave_norm b ξ, add_mul]; exact add_le_add (h _) (h _)

/-- The right side of the inequality is a continuous function of `u`. -/
lemma right_cont (t : ℝ) : Continuous fun u : L2 Ω => ∫ ξ, weight t ξ * trans b u ξ := by
  rw [continuous_iff_continuousAt]
  intro u
  refine continuousAt_of_dominated (bound := fun ξ => weight t ξ * (volume.real Ω * (‖u‖+1)^2)) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun v => (trans_int b t v).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds u one_pos] with v hv
    refine Eventually.of_forall fun ξ => ?_
    have tn : 0 ≤ trans b v ξ := by unfold trans; positivity
    rw [Real.norm_of_nonneg (mul_nonneg (weight_nonneg _ _) tn)]
    refine mul_le_mul_of_nonneg_left ((trans_le b v ξ).trans ?_) (weight_nonneg _ _)
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) measureReal_nonneg
    rw [Metric.mem_ball, dist_eq_norm] at hv
    linarith [norm_sub_norm_le v u]
  · exact (weight_int t).mul_const _
  · refine Eventually.of_forall fun ξ => ?_
    unfold trans
    fun_prop

end

lemma sqint (f : 𝓢(E, ℂ)) : Integrable fun x => ‖f x‖^2 :=
  (memLp_two_iff_integrable_sq_norm f.continuous.aestronglyMeasurable).mp
    (f.memLp 2 two_ne_zero volume)

/-- A real test function as a complex Schwartz function. -/
def schwartz {φ : E → ℝ} (h : Test Ω φ) : 𝓢(E, ℂ) :=
  HasCompactSupport.toSchwartzMap (f := fun x => (φ x : ℂ))
    (h.compact.comp_left (g := fun r : ℝ => (r:ℂ)) rfl) (Complex.ofRealCLM.contDiff.comp h.smooth)

lemma schwartz_apply {φ : E → ℝ} (h : Test Ω φ) (x : E) : schwartz h x = φ x := rfl

/-- The Fourier transform of a derivative. -/
lemma der (Φ : 𝓢(E, ℂ)) (i : Fin 2) (ξ : E) : ‖𝓕 (∂_{EuclideanSpace.single i (1:ℝ)} Φ) ξ‖^2 =
    (2*π)^2 * (ξ i)^2 * ‖𝓕 Φ ξ‖^2 := by
  rw [SchwartzMap.fourier_lineDerivOp_eq, smul_apply,
    SchwartzMap.smulLeftCLM_apply_apply (by fun_prop), norm_smul, norm_smul, mul_pow, mul_pow]
  simp [abs_of_pos pi_pos, EuclideanSpace.inner_single_right]
  ring

lemma grad_co {φ : E → ℝ} (x : E) (i : Fin 2) :
    gradient φ x i = fderiv ℝ φ x (EuclideanSpace.single i 1) := by
  have h : ⟪gradient φ x, EuclideanSpace.single i (1:ℝ)⟫ = fderiv ℝ φ x (EuclideanSpace.single i 1) :=
    InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)
  rw [← h, EuclideanSpace.inner_single_right]; simp

lemma sumd {φ : E → ℝ} (h : Test Ω φ) (x : E) :
    ‖(∂_{EuclideanSpace.single (0 : Fin 2) (1:ℝ)} (schwartz h)) x‖^2 +
      ‖(∂_{EuclideanSpace.single (1 : Fin 2) (1:ℝ)} (schwartz h)) x‖^2 = ‖gradient φ x‖^2 := by
  have d : HasFDerivAt (fun x => (φ x : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ φ x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x (h.smooth.differentiable (by simp) x).hasFDerivAt
  have c : ∀ i : Fin 2,
      ‖(∂_{EuclideanSpace.single i (1:ℝ)} (schwartz h)) x‖^2 = (gradient φ x i)^2 := by
    intro i
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
    change ‖fderiv ℝ (fun x => (φ x : ℂ)) x _‖^2 = _
    rw [d.fderiv, grad_co]; simp
  rw [c, c, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]

lemma wave_int {φ : E → ℝ} (h : Test Ω φ) (ξ : E) {f : ℝ → ℝ} (cf : Continuous f) :
    Integrable fun x : E => f (2*π*⟪x, ξ⟫) * φ x := by
  have c : Continuous fun x : E => f (2*π*⟪x, ξ⟫) := by fun_prop
  exact (c.mul h.smooth.continuous).integrable_of_hasCompactSupport h.compact.mul_left

lemma split_int {a c : E → ℝ} (ha : Integrable a) (hc : Integrable c) :
    ∫ x, ((a x : ℂ) - (c x : ℂ) * Complex.I) =
      ((∫ x, a x : ℝ) : ℂ) - ((∫ x, c x : ℝ) : ℂ) * Complex.I := by
  have h1 : Integrable fun x => (a x : ℂ) := Complex.ofRealCLM.integrable_comp ha
  have h2 : Integrable fun x => (c x : ℂ) := Complex.ofRealCLM.integrable_comp hc
  rw [integral_sub h1 (h2.mul_const Complex.I), integral_mul_const]
  congr 1
  · exact integral_complex_ofReal
  · congr 1; exact integral_complex_ofReal

/-- The real and the imaginary part of the Fourier transform. -/
lemma parts {φ : E → ℝ} (h : Test Ω φ) (ξ : E) : ‖𝓕 (schwartz h) ξ‖^2 =
    (∫ x, cos (2*π*⟪x, ξ⟫) * φ x)^2 + (∫ x, sin (2*π*⟪x, ξ⟫) * φ x)^2 := by
  have k : 𝓕 (schwartz h) ξ = ((∫ x, cos (2*π*⟪x, ξ⟫) * φ x : ℝ) : ℂ) -
      ((∫ x, sin (2*π*⟪x, ξ⟫) * φ x : ℝ) : ℂ) * Complex.I := by
    rw [SchwartzMap.fourier_coe, Real.fourier_eq',
      ← split_int (wave_int h ξ continuous_cos) (wave_int h ξ continuous_sin)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    beta_reduce
    rw [schwartz_apply, Complex.exp_mul_I, smul_eq_mul, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      show -2*π*⟪x, ξ⟫ = -(2*π*⟪x, ξ⟫) by ring, cos_neg, sin_neg]
    push_cast; ring
  rw [k, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- For a test function `∫ |φ̂|² = ∫ φ²` and `∫ |2πξ|² |φ̂|² = ∫ |∇φ|²`, by the theorem of
Plancherel. -/
lemma test_planch {φ : E → ℝ} (h : Test Ω φ) : ∃ F : E → ℝ,
    (∀ ξ, F ξ = (∫ x, cos (2*π*⟪x, ξ⟫) * φ x)^2 + (∫ x, sin (2*π*⟪x, ξ⟫) * φ x)^2) ∧
    Integrable F ∧ Integrable (fun ξ => (2*π*‖ξ‖)^2 * F ξ) ∧
    ∫ ξ, F ξ = ∫ x, φ x^2 ∧ ∫ ξ, (2*π*‖ξ‖)^2 * F ξ = ∫ x, ‖gradient φ x‖^2 := by
  have ns : ∀ ξ : E, (2*π*‖ξ‖)^2 * ‖𝓕 (schwartz h) ξ‖^2 =
      ‖𝓕 (∂_{EuclideanSpace.single (0 : Fin 2) (1:ℝ)} (schwartz h)) ξ‖^2 +
      ‖𝓕 (∂_{EuclideanSpace.single (1 : Fin 2) (1:ℝ)} (schwartz h)) ξ‖^2 := by
    intro ξ
    rw [der, der, mul_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]; ring
  refine ⟨fun ξ => ‖𝓕 (schwartz h) ξ‖^2, parts h, sqint _, ?_, ?_, ?_⟩
  · simp_rw [ns]; exact (sqint _).add (sqint _)
  · rw [SchwartzMap.integral_norm_sq_fourier]; simp [schwartz_apply]
  · simp_rw [ns]
    rw [integral_add (sqint _) (sqint _), SchwartzMap.integral_norm_sq_fourier,
      SchwartzMap.integral_norm_sq_fourier, ← integral_add (sqint _) (sqint _)]
    simp_rw [sumd]

/-- `t ∫ u² - ∫ |∇u|² ≤ ∫ (t - |2πξ|²)₊ |û|²` on `H¹₀(Ω)`: first for test functions, then for
their limits. -/
lemma below (b : Bornology.IsBounded Ω) (t : ℝ) {u : L2 Ω × G2 Ω} (hu : u ∈ H Ω) :
    t * ⟪u.1, u.1⟫ - ⟪u.2, u.2⟫ ≤ ∫ ξ, weight t ξ * trans b u.1 ξ := by
  have cl : IsClosed {u : L2 Ω × G2 Ω |
      t * ⟪u.1, u.1⟫ - ⟪u.2, u.2⟫ ≤ ∫ ξ, weight t ξ * trans b u.1 ξ} :=
    isClosed_le ((continuous_const.mul (continuous_fst.inner continuous_fst)).sub
      (continuous_snd.inner continuous_snd)) ((right_cont b t).comp continuous_fst)
  refine closure_minimal ?_ cl hu
  rintro u ⟨φ, h, a, c⟩
  obtain ⟨F, hF, i0, i1, e0, e1⟩ := test_planch h
  have out : ∀ x ∉ Ω, φ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport fun k => hx (h.inside k)
  have outg : ∀ x ∉ Ω, gradient φ x = 0 := fun x hx => by
    have : fderiv ℝ φ x = 0 := by
      by_contra k
      exact hx (h.inside (support_fderiv_subset ℝ k))
    simp [gradient, this]
  have E0 : ⟪u.1, u.1⟫ = ∫ ξ, F ξ := by
    rw [e0, L2.inner_def]
    refine Eq.trans ?_ (setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω)
      fun x hx => by rw [out x hx]; norm_num)
    refine integral_congr_ae ?_
    filter_upwards [a] with x a
    rw [a, real_inner_self_eq_norm_sq]; simp
  have E1 : ⟪u.2, u.2⟫ = ∫ ξ, (2*π*‖ξ‖)^2 * F ξ := by
    rw [e1, L2.inner_def]
    refine Eq.trans ?_ (setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω)
      fun x hx => by rw [outg x hx]; norm_num)
    refine integral_congr_ae ?_
    filter_upwards [c] with x a
    rw [a, real_inner_self_eq_norm_sq]
  have tr : ∀ {f : ℝ → ℝ} (cf : Continuous f) (bf : ∀ t, |f t| ≤ 1) (ξ : E),
      ⟪(memLp_wave b f cf bf ξ).toLp _, u.1⟫ = ∫ x, f (2*π*⟪x, ξ⟫) * φ x := fun cf bf ξ => by
    rw [pair_eq b cf bf]
    refine Eq.trans ?_ (setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω)
      fun x hx => by rw [out x hx, mul_zero])
    refine integral_congr_ae ?_
    filter_upwards [a] with x a
    rw [a]
  have T : ∀ ξ, trans b u.1 ξ = F ξ := fun ξ => by
    rw [hF, trans, wc, ws, tr continuous_cos abs_cos_le_one, tr continuous_sin abs_sin_le_one]
  change t * ⟪u.1, u.1⟫ - ⟪u.2, u.2⟫ ≤ ∫ ξ, weight t ξ * trans b u.1 ξ
  rw [E0, E1, ← integral_const_mul, ← integral_sub (i0.const_mul t) i1]
  refine integral_mono ((i0.const_mul t).sub i1) (trans_int b t u.1) fun ξ => ?_
  have F0 : 0 ≤ F ξ := by rw [hF]; positivity
  change t * F ξ - (2*π*‖ξ‖)^2 * F ξ ≤ weight t ξ * trans b u.1 ξ
  rw [T, ← sub_mul]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) F0

/-- Step 2, the part (a) of geo.drums.weyl (Berezin, Li and Yau). -/
theorem berezin (b : Bornology.IsBounded Ω) {e : HilbertBasis ℕ ℝ (L2 Ω)}
    {g : ℕ → G2 Ω} {l : ℕ → ℝ} (T : IsTones Ω e g l) {t : ℝ} (ht : 0 < t) (S : Finset ℕ) :
    ∑ k ∈ S, (t - l k) ≤ volume.real Ω / (8*π) * t^2 := by
  have h1 : ∀ k, t - l k ≤ ∫ ξ, weight t ξ * trans b (e k) ξ := by
    intro k
    have := below b t (T.mem k)
    rw [T.weak k _ (T.mem k)] at this
    have n : ⟪e k, e k⟫ = 1 := by rw [real_inner_self_eq_norm_sq, e.orthonormal.1 k]; norm_num
    simp only [n, mul_one] at this
    exact this
  have bes : ∀ ξ, ∑ k ∈ S, trans b (e k) ξ ≤ volume.real Ω := by
    intro ξ
    have h : ∀ v : L2 Ω, ∑ k ∈ S, ⟪v, e k⟫^2 ≤ ‖v‖^2 := fun v => by
      have := e.orthonormal.sum_inner_products_le (s := S) v
      simpa [real_inner_comm] using this
    simp only [trans, Finset.sum_add_distrib]
    rw [← wave_norm b ξ]
    exact add_le_add (h _) (h _)
  calc ∑ k ∈ S, (t - l k) ≤ ∑ k ∈ S, ∫ ξ, weight t ξ * trans b (e k) ξ :=
        Finset.sum_le_sum fun k _ => h1 k
    _ = ∫ ξ, ∑ k ∈ S, weight t ξ * trans b (e k) ξ :=
        (integral_finsetSum _ fun k _ => trans_int b t _).symm
    _ ≤ ∫ ξ, weight t ξ * volume.real Ω := by
        refine integral_mono (integrable_finsetSum _ fun k _ => trans_int b t _)
          ((weight_int t).mul_const _) fun ξ => ?_
        beta_reduce
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (bes ξ) (weight_nonneg _ _)
    _ = _ := by rw [integral_mul_const, weight_integral ht]; ring

end Arche.Lessons.GeoPlane.Waves
