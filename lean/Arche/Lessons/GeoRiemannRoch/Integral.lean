import Arche.Lessons.GeoRiemannRoch.Shared

/-! The integral of a form of degree two on a compact Riemann surface as an integral against the
measure of the positive form `σ`. This gives its independence of the charts and of the functions
`χ_i` that cut the surface into pieces (`geo.riemann-roch.forms`, *Integrals*). -/

open MeasureTheory Set Topology Filter Complex
open scoped ContDiff Manifold ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Arche.Lessons.GeoRiemannRoch.Integral
open Shared

lemma det_mul (a : ℂ) :
    ((ContinuousLinearMap.toSpanSingleton ℂ a).restrictScalars ℝ : ℂ →L[ℝ] ℂ).det = ‖a‖^2 := by
  rw [ContinuousLinearMap.det]
  have : ((ContinuousLinearMap.toSpanSingleton ℂ a).restrictScalars ℝ : ℂ →ₗ[ℝ] ℂ)
      = Algebra.lmul ℝ ℂ a := by
    ext; simp [mul_comm]
  erw [this]
  rw [← Algebra.norm_apply, Algebra.norm_complex_apply, normSq_eq_norm_sq]

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [T2Space X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] (c : Cutoff X)

lemma symm_meas (e : Chart X) : AEMeasurable e.1.symm (volume.restrict e.1.target) :=
  e.1.continuousOn_symm.aemeasurable e.1.open_target.measurableSet

/-- The measure of `σ = ∑ χ_i dx_i ∧ dy_i`. -/
def μ : Measure X := ∑ i, ((volume.restrict (c.chart i).1.target).withDensity
  fun z => ENNReal.ofReal (c.χ i ((c.chart i).1.symm z))).map (c.chart i).1.symm

lemma dens_meas (i : c.ι) : AEMeasurable (fun z => ENNReal.ofReal (c.χ i ((c.chart i).1.symm z)))
    (volume.restrict (c.chart i).1.target) :=
  ((c.smooth i).continuous.measurable.comp_aemeasurable (symm_meas (c.chart i))).ennreal_ofReal

lemma lint {g : X → ℝ≥0∞} (hg : Measurable g) : ∫⁻ x, g x ∂(μ c) =
    ∑ i, ∫⁻ z in (c.chart i).1.target,
      ENNReal.ofReal (c.χ i ((c.chart i).1.symm z)) * g ((c.chart i).1.symm z) := by
  rw [μ, lintegral_finsetSum_measure]
  refine Finset.sum_congr rfl fun i _ => ?_
  have m := (symm_meas (c.chart i)).mono_ac (withDensity_absolutelyContinuous _
    fun z => ENNReal.ofReal (c.χ i ((c.chart i).1.symm z)))
  rw [lintegral_map' hg.aemeasurable m]
  exact lintegral_withDensity_eq_lintegral_mul₀ (dens_meas c i)
    (hg.comp_aemeasurable (symm_meas (c.chart i)))

lemma image_ov (e e' : Chart X) : tr e e' '' ov e e' = ov e' e := by
  ext w; constructor
  · rintro ⟨z, hz, rfl⟩; exact tr_maps hz
  · intro hw
    refine ⟨tr e' e w, tr_maps hw, ?_⟩
    rw [tr, tr_symm hw]; exact e'.1.right_inv (mem_ov.1 hw).1

lemma inj_ov (e e' : Chart X) : InjOn (tr e e') (ov e e') := fun z hz w hw h => by
  have := congrArg e'.1.symm h
  rw [tr_symm hz, tr_symm hw] at this
  exact e.1.symm.injOn (mem_ov.1 hz).1 (mem_ov.1 hw).1 this

/-- Change of variables between two charts. -/
lemma change_lint (e e' : Chart X) (h : X → ℝ≥0∞) :
    ∫⁻ z in ov e' e, h (e'.1.symm z) =
      ∫⁻ w in ov e e', ENNReal.ofReal (‖deriv (tr e e') w‖^2) * h (e.1.symm w) := by
  rw [← image_ov e e', lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
    (ov_open e e').measurableSet
    (fun z hz => ((tr_deriv hz).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt) (inj_ov e e')]
  refine setLIntegral_congr_fun (ov_open e e').measurableSet fun w hw => ?_
  rw [tr_symm hw, det_mul, abs_of_nonneg (sq_nonneg _)]

/-- In every chart the measure is `σ_e dx dy`. -/
lemma chart_lint (e : Chart X) {g : X → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x in e.1.source, g x ∂(μ c) =
      ∫⁻ z in e.1.target, ENNReal.ofReal (c.sden e z) * g (e.1.symm z) := by
  have ms := e.1.open_source.measurableSet
  rw [← lintegral_indicator ms, lint c (hg.indicator ms)]
  have term : ∀ i, ∫⁻ z in (c.chart i).1.target, ENNReal.ofReal (c.χ i ((c.chart i).1.symm z))
        * e.1.source.indicator g ((c.chart i).1.symm z)
      = ∫⁻ w in e.1.target, ENNReal.ofReal (‖deriv (tr e (c.chart i)) w‖^2)
        * (ENNReal.ofReal (c.χ i (e.1.symm w)) * g (e.1.symm w)) := by
    intro i
    have a : ∫⁻ z in (c.chart i).1.target, ENNReal.ofReal (c.χ i ((c.chart i).1.symm z))
        * e.1.source.indicator g ((c.chart i).1.symm z) = ∫⁻ z in ov (c.chart i) e,
          (fun x => ENNReal.ofReal (c.χ i x) * g x) ((c.chart i).1.symm z) := by
      rw [← lintegral_indicator (c.chart i).1.open_target.measurableSet,
        ← lintegral_indicator (ov_open _ _).measurableSet]
      congr 1; ext z
      by_cases h1 : z ∈ (c.chart i).1.target
      · rw [indicator_of_mem h1]
        by_cases h2 : (c.chart i).1.symm z ∈ e.1.source
        · rw [indicator_of_mem h2, indicator_of_mem (mem_ov.2 ⟨h1, h2⟩)]
        · rw [indicator_of_notMem h2, indicator_of_notMem fun h => h2 (mem_ov.1 h).2, mul_zero]
      · rw [indicator_of_notMem h1, indicator_of_notMem fun h => h1 (mem_ov.1 h).1]
    rw [a, change_lint e (c.chart i) (fun x => ENNReal.ofReal (c.χ i x) * g x), ← lintegral_indicator e.1.open_target.measurableSet,
        ← lintegral_indicator (ov_open _ _).measurableSet]
    congr 1; ext z
    by_cases h1 : z ∈ e.1.target
    · rw [indicator_of_mem h1]
      by_cases h2 : e.1.symm z ∈ (c.chart i).1.source
      · rw [indicator_of_mem (mem_ov.2 ⟨h1, h2⟩)]
      · rw [indicator_of_notMem fun h => h2 (mem_ov.1 h).2, c.zero h2]; simp
    · rw [indicator_of_notMem h1, indicator_of_notMem fun h => h1 (mem_ov.1 h).1]
  simp_rw [term]
  have me := symm_meas e
  rw [← lintegral_finsetSum' _ fun i _ => ?_]
  · refine setLIntegral_congr_fun e.1.open_target.measurableSet fun w _ => ?_
    simp only [Cutoff.sden]
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (c.nonneg i _) (sq_nonneg _),
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ENNReal.ofReal_mul (c.nonneg i _)]; ring
  · refine AEMeasurable.mul ?_ (((c.smooth i).continuous.measurable.comp_aemeasurable me).ennreal_ofReal.mul
      (hg.comp_aemeasurable me))
    exact (((measurable_deriv _).norm.pow_const 2).ennreal_ofReal).aemeasurable

lemma sden_meas (e : Chart X) :
    AEMeasurable (fun z => ENNReal.ofReal (c.sden e z)) (volume.restrict e.1.target) :=
  ((c.σ.smooth e).continuousOn.aemeasurable e.1.open_target.measurableSet).ennreal_ofReal

lemma restrict_eq (e : Chart X) : (μ c).restrict e.1.source =
    ((volume.restrict e.1.target).withDensity fun z => ENNReal.ofReal (c.sden e z)).map e.1.symm := by
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  have m := (symm_meas e).mono_ac (withDensity_absolutelyContinuous _
    fun z => ENNReal.ofReal (c.sden e z))
  rw [chart_lint c e hg, lintegral_map' hg.aemeasurable m]
  exact (lintegral_withDensity_eq_lintegral_mul₀ (sden_meas c e)
    (hg.comp_aemeasurable (symm_meas e))).symm

instance : IsFiniteMeasure (μ c) := by
  constructor
  rw [← setLIntegral_one, Measure.restrict_univ, lint c measurable_const]
  refine ENNReal.sum_lt_top.2 fun i _ => ?_
  let K := (c.chart i).1 '' tsupport (c.χ i)
  have cK : IsCompact K := ((isClosed_tsupport _).isCompact).image_of_continuousOn
    ((c.chart i).1.continuousOn.mono (c.supp i))
  have le : ∀ z ∈ (c.chart i).1.target, ENNReal.ofReal (c.χ i ((c.chart i).1.symm z)) * 1
      ≤ K.indicator (fun _ => 1) z := by
    intro z hz
    by_cases h : (c.chart i).1.symm z ∈ tsupport (c.χ i)
    · rw [indicator_of_mem (show z ∈ K from ⟨_, h, (c.chart i).1.right_inv hz⟩), mul_one, ENNReal.ofReal_le_one,
        ← c.sum ((c.chart i).1.symm z)]
      exact Finset.single_le_sum (fun j _ => c.nonneg j _) (Finset.mem_univ i)
    · rw [image_eq_zero_of_notMem_tsupport h]; simp
  refine (setLIntegral_mono' (c.chart i).1.open_target.measurableSet le).trans_lt ?_
  refine (setLIntegral_le_lintegral _ _).trans_lt ?_
  rw [lintegral_indicator cK.measurableSet]; simpa using cK.measure_lt_top

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The integral of a function that is `0` outside a chart. -/
lemma int_chart (e : Chart X) {G : X → F} (hG : AEStronglyMeasurable G (μ c))
    (h0 : ∀ x ∉ e.1.source, G x = 0) :
    ∫ x, G x ∂(μ c) = ∫ z in e.1.target, c.sden e z • G (e.1.symm z) := by
  have m := (symm_meas e).mono_ac (withDensity_absolutelyContinuous _
    fun z => ENNReal.ofReal (c.sden e z))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0]
  have h := hG.restrict (s := e.1.source)
  rw [restrict_eq] at h ⊢
  rw [integral_map m h, integral_withDensity_eq_integral_toReal_smul₀ (sden_meas c e)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun e.1.open_target.measurableSet fun z hz => ?_
  rw [ENNReal.toReal_ofReal (c.sden_pos hz).le]

/-- The quotient of a form by `σ`, a function on the surface. -/
def quot (ρ : Form2 X F) (x : X) : F :=
  let e : Chart X := ⟨chartAt ℂ x, chart_mem_atlas ℂ x⟩
  (c.sden e (e.1 x))⁻¹ • ρ.den e (e.1 x)

lemma quot_spec (ρ : Form2 X F) (e : Chart X) {z : ℂ} (hz : z ∈ e.1.target) :
    ρ.den e z = c.sden e z • quot c ρ (e.1.symm z) := by
  let x := e.1.symm z
  let e' : Chart X := ⟨chartAt ℂ x, chart_mem_atlas ℂ x⟩
  have h : z ∈ ov e e' := mem_ov.2 ⟨hz, mem_chart_source ℂ x⟩
  have p := c.sden_pos (mem_ov.1 (tr_maps h)).1
  have q := c.σ.change e e' z h
  change c.sden e z = _ • c.sden e' (tr e e' z) at q
  change _ = _ • ((c.sden e' (tr e e' z))⁻¹ • ρ.den e' (tr e e' z))
  rw [q, ρ.change e e' z h, smul_eq_mul, smul_smul, mul_assoc, mul_inv_cancel₀ p.ne', mul_one]

lemma quot_smooth (ρ : Form2 X F) : Smooth (quot c ρ) := fun e => by
  have : ContDiffOn ℝ ∞ (fun z => (c.sden e z)⁻¹ • ρ.den e z) e.1.target :=
    ((c.σ.smooth e).inv fun z hz => (c.sden_pos hz).ne').smul (ρ.smooth e)
  refine this.congr fun z hz => ?_
  rw [quot_spec c ρ e hz, smul_smul, inv_mul_cancel₀ (c.sden_pos hz).ne', one_smul]; rfl

lemma integrable [SecondCountableTopology F] {u : X → F} (hu : Continuous u) :
    Integrable u (μ c) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hu.continuousOn
  exact Integrable.of_bound hu.aestronglyMeasurable C (ae_of_all _ fun x => hC x (mem_univ x))

/-- The integral of `ρ = r σ` is `∫ r dμ`. -/
theorem integral_eq [SecondCountableTopology F] [CompleteSpace F] (ρ : Form2 X F) :
    c.integral ρ = ∫ x, quot c ρ x ∂(μ c) := by
  have cq := (quot_smooth c ρ).continuous
  have : ∀ x, quot c ρ x = ∑ i, c.χ i x • quot c ρ x := fun x => by
    rw [← Finset.sum_smul, c.sum, one_smul]
  have ci : ∀ i, Continuous fun x => c.χ i x • quot c ρ x := fun i =>
    (c.smooth i).continuous.smul cq
  conv_rhs => arg 2; ext x; rw [this x]
  rw [integral_finsetSum _ fun i _ => integrable c (ci i), Cutoff.integral]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [int_chart c (c.chart i) (ci i).aestronglyMeasurable
    fun x hx => by rw [c.zero hx, zero_smul]]
  refine setIntegral_congr_fun (c.chart i).1.open_target.measurableSet fun z hz => ?_
  rw [quot_spec c ρ _ hz, smul_smul, smul_smul, mul_comm]

/-- The integral does not depend on the functions `χ_i` or on the charts. -/
theorem integral_indep [SecondCountableTopology F] [CompleteSpace F] (c c' : Cutoff X)
    (ρ : Form2 X F) : c.integral ρ = c'.integral ρ := by
  have cq := (quot_smooth c' ρ).continuous
  rw [integral_eq c', Cutoff.integral]
  have ci : ∀ i, Continuous fun x => c.χ i x • quot c' ρ x := fun i =>
    (c.smooth i).continuous.smul cq
  have : ∀ x, quot c' ρ x = ∑ i, c.χ i x • quot c' ρ x := fun x => by
    rw [← Finset.sum_smul, c.sum, one_smul]
  conv_rhs => arg 2; ext x; rw [this x]
  rw [integral_finsetSum _ fun i _ => integrable c' (ci i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [int_chart c' (c.chart i) (ci i).aestronglyMeasurable
    fun x hx => by rw [c.zero hx, zero_smul]]
  refine setIntegral_congr_fun (c.chart i).1.open_target.measurableSet fun z hz => ?_
  rw [quot_spec c' ρ _ hz, smul_smul, smul_smul, mul_comm]

end Arche.Lessons.GeoRiemannRoch.Integral
