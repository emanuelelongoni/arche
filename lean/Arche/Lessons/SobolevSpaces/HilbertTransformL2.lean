import Arche.Lessons.SobolevSpaces.HilbertTransformDef
import Arche.Lessons.SobolevSpaces.HilbertTransformKernel
import Arche.Lessons.SobolevSpaces.HausdorffYoung
import Arche.Lessons.SobolevSpaces.Weak

open MeasureTheory Set Filter Topology FourierTransform ContinuousLinearMap
open scoped ENNReal NNReal Real Convolution
noncomputable section
namespace Arche.Lessons.SobolevSpaces.HilbertTransformL2
open HilbertTransformDef HilbertTransformKernel

/-! ### The limit in the definition exists -/

/-- The symmetric form of the principal value: the two signs cancel. -/
def sym (f : ℝ → ℂ) (x y : ℝ) : ℂ := (f (x - y) - f (x + y)) / y

lemma sym_integrable {f : ℝ → ℂ} (hf : IsTest f) (x : ℝ) : IntegrableOn (sym f x) (Ioi 0) := by
  obtain ⟨L, hL⟩ := hf.smooth.lipschitzWith_of_hasCompactSupport hf.compact (by simp)
  obtain ⟨T, hT, h0⟩ := hf.radius
  have m : Measurable (sym f x) := by
    have := hf.smooth.continuous.measurable
    unfold sym; fun_prop
  have b : IntegrableOn ((Ioc 0 (T + |x|)).indicator fun _ => 2 * (L:ℝ)) (Ioi 0) := by
    refine Integrable.integrableOn ((integrable_indicator_iff measurableSet_Ioc).mpr ?_)
    exact integrableOn_const measure_Ioc_lt_top.ne
  refine b.mono' m.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have hy : 0 < y := hy
  by_cases h : y ≤ T + |x|
  · rw [indicator_of_mem (show y ∈ Ioc 0 (T + |x|) from ⟨hy, h⟩), sym, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy,
      div_le_iff₀ hy]
    have := hL.dist_le_mul (x - y) (x + y)
    rw [dist_eq_norm, Real.dist_eq, show x - y - (x + y) = -(2 * y) by ring, abs_neg,
      abs_of_pos (by positivity)] at this
    linarith
  · have h := not_le.mp h
    have a := abs_le.mp (le_refl |x|)
    rw [sym, h0 (x - y) ((by linarith [a.1, a.2] : T ≤ -(x - y)).trans (neg_le_abs _)),
      h0 (x + y) ((by linarith [a.1, a.2] : T ≤ x + y).trans (le_abs_self _)), sub_zero, zero_div, norm_zero]
    exact indicator_nonneg (fun _ _ => by positivity) _

lemma cut_integrable {f : ℝ → ℂ} (hf : IsTest f) (x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun y => f (x - y) / (y:ℂ)) {y : ℝ | ε < |y|} := by
  have ms : MeasurableSet {y : ℝ | ε < |y|} := measurableSet_lt measurable_const continuous_abs.measurable
  have m : Measurable fun y : ℝ => f (x - y) / (y:ℂ) := by
    have := hf.smooth.continuous.measurable
    fun_prop
  refine ((hf.integrable.comp_sub_left x).norm.mul_const ε⁻¹).integrableOn.mono' m.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem ms] with y hy
  have hy : ε < |y| := hy
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_eq_mul_inv]
  gcongr

/-- For a test function the limit in the definition exists at every point. -/
lemma limit_exists {f : ℝ → ℂ} (hf : IsTest f) (x : ℝ) :
    Tendsto (cutIntegral f x) (𝓝[>] 0) (𝓝 (∫ y in Ioi (0:ℝ), sym f x y)) := by
  have e (ε : ℝ) (hε : 0 < ε) :
      ∫ y in Ioi (0:ℝ), (Ioi ε).indicator (sym f x) y = cutIntegral f x ε := by
    have ms : MeasurableSet {y : ℝ | ε < |y|} := measurableSet_lt measurable_const continuous_abs.measurable
    rw [cutIntegral, ← integral_indicator ms, fold ((integrable_indicator_iff ms).mpr (cut_integrable hf x hε))]
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    have hy : 0 < y := hy
    by_cases h : ε < y
    · rw [indicator_of_mem h, indicator_of_mem (by simpa [abs_of_pos hy] using h),
        indicator_of_mem (by simpa [abs_of_pos hy] using h), sym]
      push_cast; rw [sub_neg_eq_add]; ring
    · rw [indicator_of_notMem h, indicator_of_notMem (by simpa [abs_of_pos hy] using h),
        indicator_of_notMem (by simpa [abs_of_pos hy] using h), add_zero]
  refine Tendsto.congr' (eventually_nhdsWithin_of_forall e) ?_
  refine tendsto_integral_filter_of_dominated_convergence (fun y => ‖sym f x y‖)
    (.of_forall fun ε => (sym_integrable hf x).aestronglyMeasurable.indicator measurableSet_Ioi)
    (.of_forall fun ε => .of_forall fun y => norm_indicator_le_norm_self _ _) (sym_integrable hf x).norm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < y from hy)] with ε hε
  rw [indicator_of_mem (show y ∈ Ioi ε from hε.2)]

lemma hilbert_limit {f : ℝ → ℂ} (hf : IsTest f) (x : ℝ) :
    Tendsto (cutIntegral f x) (𝓝[>] 0) (𝓝 (limUnder (𝓝[>] 0) (cutIntegral f x))) :=
  tendsto_nhds_limUnder ⟨_, limit_exists hf x⟩

/-! ### Step 2: the operator on square integrable functions -/

/-- The space of square integrable functions. -/
abbrev L2 := Lp ℂ 2 (volume : Measure ℝ)

lemma m_measurable : Measurable m := by
  unfold m
  have : Measurable Real.sign := by
    unfold Real.sign
    exact Measurable.ite measurableSet_Iio measurable_const
      (Measurable.ite measurableSet_Ioi measurable_const measurable_const)
  fun_prop

lemma m_norm {ξ : ℝ} (h : ξ ≠ 0) : ‖m ξ‖ = 1 := by
  rcases lt_or_gt_of_ne h with h | h
  · simp [m, Real.sign_of_neg h]
  · simp [m, Real.sign_of_pos h]

lemma m_sq {ξ : ℝ} (h : ξ ≠ 0) : m ξ * m ξ = -1 := by
  rcases lt_or_gt_of_ne h with h | h
  · simp [m, Real.sign_of_neg h]
  · simp [m, Real.sign_of_pos h]

lemma ae_ne : ∀ᵐ ξ : ℝ, ξ ≠ 0 := by simp [ae_iff]

lemma m_mem (u : L2) : MemLp (fun ξ => m ξ * u ξ) 2 volume := by
  refine (Lp.memLp u).of_le (m_measurable.aestronglyMeasurable.mul (Lp.aestronglyMeasurable u)) ?_
  filter_upwards [ae_ne] with ξ h
  rw [norm_mul, m_norm h, one_mul]

/-- Multiplication by `-i sgn ξ`, a linear isometry. -/
def mult : L2 →ₗᵢ[ℂ] L2 where
  toFun u := (m_mem u).toLp _
  map_add' u v := by
    ext1
    filter_upwards [(m_mem (u + v)).coeFn_toLp, (m_mem u).coeFn_toLp, (m_mem v).coeFn_toLp,
      Lp.coeFn_add u v, Lp.coeFn_add ((m_mem u).toLp _) ((m_mem v).toLp _)] with ξ h1 h2 h3 h4 h5
    rw [h1, h5, h4, Pi.add_apply, Pi.add_apply, h2, h3, mul_add]
  map_smul' c u := by
    ext1
    filter_upwards [(m_mem (c • u)).coeFn_toLp, (m_mem u).coeFn_toLp,
      Lp.coeFn_smul c u, Lp.coeFn_smul c ((m_mem u).toLp _)] with ξ h1 h2 h4 h5
    simp only [RingHom.id_apply]
    rw [h1, h5, h4, Pi.smul_apply, Pi.smul_apply, h2, smul_eq_mul, smul_eq_mul]; ring
  norm_map' u := by
    change ‖(m_mem u).toLp _‖ = _
    rw [Lp.norm_toLp, Lp.norm_def]
    congr 1
    refine eLpNorm_congr_norm_ae (m_mem u).aestronglyMeasurable (Lp.aestronglyMeasurable u) ?_
    filter_upwards [ae_ne] with ξ h
    rw [norm_mul, m_norm h, one_mul]

lemma mult_ae (u : L2) : mult u =ᵐ[volume] fun ξ => m ξ * u ξ := (m_mem u).coeFn_toLp

lemma mult_mult (u : L2) : mult (mult u) = -u := by
  ext1
  filter_upwards [mult_ae (mult u), mult_ae u, Lp.coeFn_neg u, ae_ne] with ξ h1 h2 h3 h
  rw [h1, h2, h3, Pi.neg_apply, ← mul_assoc, m_sq h, neg_one_mul]

/-- The transform of square integrable functions agrees with the integral. -/
lemma transform_ae {f : ℝ → ℂ} (h1 : Integrable f) (h2 : MemLp f 2 volume) :
    (𝓕 (h2.toLp f) : L2) =ᵐ[volume] 𝓕 f := by
  obtain ⟨F, -, uniq, -, -, agree⟩ := Transform.Plancherel.extension
  have := uniq (Lp.fourierTransformₗᵢ ℝ ℂ).toContinuousLinearEquiv.toContinuousLinearMap
    fun g => SchwartzMap.toLp_fourier_eq g
  have k : (𝓕 (h2.toLp f) : L2) = F (h2.toLp f) := by rw [← this]; rfl
  rw [k]
  exact agree f h1 h2

/-- The Hilbert transform on the space of square integrable functions. -/
def H : L2 →L[ℂ] L2 :=
  (Lp.fourierTransformₗᵢ ℝ ℂ).symm.toLinearIsometry.toContinuousLinearMap ∘L
    mult.toContinuousLinearMap ∘L (Lp.fourierTransformₗᵢ ℝ ℂ).toLinearIsometry.toContinuousLinearMap

lemma transform_H (u : L2) : (𝓕 (H u) : L2) = mult (𝓕 u) :=
  (Lp.fourierTransformₗᵢ ℝ ℂ).apply_symm_apply _

lemma H_norm (u : L2) : ‖H u‖ = ‖u‖ := by
  rw [← Lp.norm_fourier_eq (H u), transform_H, mult.norm_map, Lp.norm_fourier_eq]

lemma H_sq (u : L2) : H (H u) = -u := by
  apply (Lp.fourierTransformₗᵢ ℝ ℂ).injective
  change (𝓕 (H (H u)) : L2) = Lp.fourierTransformₗᵢ ℝ ℂ (-u)
  rw [transform_H, transform_H, mult_mult, map_neg]; rfl

/-- The convolution with the truncated kernel. -/
def conv (j : ℕ) (f : ℝ → ℂ) : ℝ → ℂ := k (1 / (j + 1)) (j + 1) ⋆[mul ℂ ℂ, volume] f

lemma eps_pos (j : ℕ) : (0:ℝ) < 1 / (j + 1) := by positivity

lemma eps_le (j : ℕ) : 1 / ((j:ℝ) + 1) ≤ j + 1 := by
  have : (1:ℝ) ≤ j + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
  rw [div_le_iff₀ (by positivity)]; nlinarith

lemma eps_tendsto : Tendsto (fun j : ℕ => 1 / ((j:ℝ) + 1)) atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat, .of_forall eps_pos⟩

/-- Step 2: at each point the convolutions converge to the Hilbert transform. -/
lemma conv_tendsto {f : ℝ → ℂ} (hf : IsTest f) (x : ℝ) :
    Tendsto (fun j => conv j f x) atTop (𝓝 (hilbert f x)) := by
  obtain ⟨T, hT, h0⟩ := hf.radius
  have t := ((hilbert_limit hf x).comp eps_tendsto).const_mul (1 / (π:ℂ))
  refine t.congr' ?_
  obtain ⟨N, hN⟩ := exists_nat_ge (T + |x|)
  filter_upwards [eventually_ge_atTop N] with j hj
  have ms : MeasurableSet {y : ℝ | 1 / ((j:ℝ) + 1) < |y|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  rw [Function.comp_apply, cutIntegral, ← integral_indicator ms, ← integral_const_mul, conv, convolution_mul]
  refine integral_congr_ae (.of_forall fun y => ?_)
  have jj : T + |x| ≤ j := hN.trans (Nat.cast_le.mpr hj)
  dsimp only
  by_cases h : 1 / ((j:ℝ) + 1) < |y|
  · rw [indicator_of_mem h]
    by_cases h' : |y| < j + 1
    · rw [k, indicator_of_mem (show y ∈ {y : ℝ | 1 / ((j:ℝ) + 1) < |y| ∧ |y| < j + 1} from ⟨h, h'⟩)]; push_cast; ring
    · have : f (x - y) = 0 := h0 _ (by
        have := abs_sub_abs_le_abs_sub y x
        rw [abs_sub_comm] at this
        linarith [not_lt.mp h'])
      rw [this]; simp
  · rw [indicator_of_notMem h, k, indicator_of_notMem (show y ∉ {y : ℝ | 1 / ((j:ℝ) + 1) < |y| ∧ |y| < j + 1} from fun h' => h h'.1)]
    simp

lemma conv_integrable {f : ℝ → ℂ} (hf : IsTest f) (j : ℕ) : Integrable (conv j f) :=
  (k_integrable (eps_pos j) _).integrable_convolution _ hf.integrable

lemma conv_memLp {f : ℝ → ℂ} (hf : IsTest f) (j : ℕ) : MemLp (conv j f) 2 volume := by
  refine Continuous.memLp_of_hasCompactSupport ?_ ((k_compact _ _).convolution _ hf.compact)
  exact hf.compact.continuous_convolution_right _ (k_integrable (eps_pos j) _).locallyIntegrable
    hf.smooth.continuous

/-- Step 2: dominated convergence for the transforms. -/
lemma conv_transform {f : ℝ → ℂ} (hf : IsTest f) : Tendsto (fun j : ℕ => eLpNorm
    (fun ξ => (𝓕 (k (1 / (j + 1)) (j + 1)) ξ - m ξ) * 𝓕 f ξ) 2 volume) atTop (𝓝 0) := by
  have cf : Continuous (𝓕 f) := HausdorffYoung.continuous_transform hf.integrable
  have mf : MemLp (𝓕 f) 2 volume := (Lp.memLp _).ae_eq (transform_ae hf.integrable (hf.memLp 2))
  refine Weak.dominated (by simp) (mf.const_mul 7) (fun j => ?_) (fun j ξ => ?_) fun ξ => ?_
  · exact ((HausdorffYoung.continuous_transform (k_integrable (eps_pos j) _)).aestronglyMeasurable.sub
      m_measurable.aestronglyMeasurable).mul cf.aestronglyMeasurable
  · rw [norm_mul, norm_mul]
    gcongr
    refine (norm_sub_le _ _).trans ?_
    have h1 := k_transform_bound (eps_pos j) (eps_le j) ξ
    have h2 : ‖m ξ‖ ≤ 1 := by
      rcases eq_or_ne ξ 0 with rfl | h
      · simp [m]
      · exact (m_norm h).le
    rw [show ‖(7:ℂ)‖ = 7 by norm_num]; linarith
  · have : Tendsto (fun j : ℕ => 𝓕 (k (1 / (j + 1)) (j + 1)) ξ) atTop (𝓝 (m ξ)) := by
      rcases eq_or_ne ξ 0 with rfl | h
      · refine tendsto_const_nhds.congr fun j => ?_
        rw [k_transform (eps_pos j) (eps_le j)]; simp [m]
      · have z : Tendsto (fun j : ℕ => ((1 / ((j:ℝ) + 1), (j:ℝ) + 1) : ℝ × ℝ)) atTop
            (𝓝[>] 0 ×ˢ atTop) := eps_tendsto.prodMk
          (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
        have c := (k_transform_tendsto h).comp z
        simpa only [Function.comp_def] using c
    simpa using (this.sub_const (m ξ)).mul_const (𝓕 f ξ)

/-- Step 2: the convolutions converge in the mean square, by Plancherel's theorem. -/
lemma conv_L2 {f : ℝ → ℂ} (hf : IsTest f) :
    Tendsto (fun j => (conv_memLp hf j).toLp (conv j f)) atTop (𝓝 (H ((hf.memLp 2).toLp f))) := by
  set u : L2 := (hf.memLp 2).toLp f
  have uf := transform_ae hf.integrable (hf.memLp 2)
  have key : Tendsto (fun j => (𝓕 ((conv_memLp hf j).toLp (conv j f)) : L2)) atTop (𝓝 (𝓕 (H u))) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    refine (conv_transform hf).congr fun j => eLpNorm_congr_ae ?_
    rw [transform_H]
    filter_upwards [transform_ae (conv_integrable hf j) (conv_memLp hf j), mult_ae (𝓕 u), uf]
      with ξ h1 h2 h3
    rw [Pi.sub_apply, h1, h2, h3, conv, Real.fourier_mul_convolution_eq (k_integrable (eps_pos j) _)
      hf.integrable]
    ring
  have := ((Lp.fourierTransformₗᵢ ℝ ℂ).symm.continuous.tendsto _).comp key
  exact (this.congr fun j => (Lp.fourierTransformₗᵢ ℝ ℂ).symm_apply_apply _).trans
    (le_of_eq (congrArg 𝓝 ((Lp.fourierTransformₗᵢ ℝ ℂ).symm_apply_apply _)))

/-- Step 2: the operator gives the Hilbert transform of each test function. -/
lemma H_test {f : ℝ → ℂ} (hf : IsTest f) : H ((hf.memLp 2).toLp f) =ᵐ[volume] hilbert f := by
  have t := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp (conv_L2 hf)
  obtain ⟨ns, hn, hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero t).exists_seq_tendsto_ae
  have e : ∀ᵐ x, ∀ j, (conv_memLp hf j).toLp (conv j f) x = conv j f x :=
    ae_all_iff.mpr fun j => (conv_memLp hf j).coeFn_toLp
  filter_upwards [hae, e] with x h1 h2
  exact tendsto_nhds_unique (h1.congr fun i => h2 (ns i)) ((conv_tendsto hf x).comp hn.tendsto_atTop)

lemma hilbert_memLp {f : ℝ → ℂ} (hf : IsTest f) : MemLp (hilbert f) 2 volume :=
  (Lp.memLp _).ae_eq (H_test hf)

/-- The test functions are dense, so the operator is determined by its values on them. -/
lemma H_unique (T : L2 →L[ℂ] L2)
    (hT : ∀ (f : ℝ → ℂ) (hf : IsTest f), T ((hf.memLp 2).toLp f) =ᵐ[volume] hilbert f) : T = H := by
  refine DFunLike.coe_injective (Continuous.ext_on
    (Lp.dense_hasCompactSupport_contDiff (μ := volume) (F := ℂ) (p := 2) (by simp))
    T.continuous H.continuous ?_)
  rintro u ⟨g, hu, hc, hs⟩
  have hg : IsTest g := ⟨hs, hc⟩
  have e : u = (hg.memLp 2).toLp g := Lp.ext (hu.trans (hg.memLp 2).coeFn_toLp.symm)
  rw [e]
  exact Lp.ext ((hT g hg).trans (H_test hg).symm)

/-- Part (a). -/
theorem part_a :
    (∀ (f : ℝ → ℂ) (_ : IsTest f), ∃ h : MemLp (hilbert f) 2 volume,
      (𝓕 (h.toLp (hilbert f)) : L2) =ᵐ[volume] fun ξ => -Complex.I * (Real.sign ξ : ℂ) * 𝓕 f ξ) ∧
    ∃! T : L2 →L[ℂ] L2,
      (∀ (f : ℝ → ℂ) (hf : IsTest f), T ((hf.memLp 2).toLp f) =ᵐ[volume] hilbert f) ∧
      (∀ u, ‖T u‖ = ‖u‖) ∧ ∀ u, T (T u) = -u := by
  refine ⟨fun f hf => ⟨hilbert_memLp hf, ?_⟩, H, ⟨fun f hf => H_test hf, H_norm, H_sq⟩, ?_⟩
  · have e : (hilbert_memLp hf).toLp (hilbert f) = H ((hf.memLp 2).toLp f) :=
      Lp.ext ((hilbert_memLp hf).coeFn_toLp.trans (H_test hf).symm)
    rw [e, transform_H]
    filter_upwards [mult_ae (𝓕 ((hf.memLp 2).toLp f)), transform_ae hf.integrable (hf.memLp 2)]
      with ξ h1 h2
    rw [h1, h2, m]
  · rintro T ⟨hT, -, -⟩
    exact H_unique T hT

end Arche.Lessons.SobolevSpaces.HilbertTransformL2
