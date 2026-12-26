import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Probability.HasLaw
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.Tactic

/-!
# How often is a triangle obtuse?

Certificate for `geo.shapes.obtuse.proof`. The plane is `ℂ`.
-/

namespace Arche.Lessons.Next.N10Shapes.Obtuse

open MeasureTheory ProbabilityTheory EuclideanGeometry Set WithLp
open scoped Real ENNReal

/-! ### Step 3: the square of the length -/

/-- `∫ r exp (-r²/2)` from `a` to infinity. -/
lemma radial (a : ℝ) (ha : 0 ≤ a) :
    ∫⁻ r in Ioi a, ENNReal.ofReal (r * Real.exp (-r ^ 2 / 2)) =
      ENNReal.ofReal (Real.exp (-a ^ 2 / 2)) := by
  have hd : ∀ x ∈ Ici a, HasDerivAt (fun r : ℝ => -Real.exp (-r ^ 2 / 2))
      (x * Real.exp (-x ^ 2 / 2)) x := by
    intro x _
    have h1 : HasDerivAt (fun r : ℝ => -r ^ 2 / 2) (-x) x := by
      have := ((hasDerivAt_pow 2 x).neg).div_const 2
      convert this using 1; simp; ring
    convert h1.exp.neg using 1; ring
  have h0 : ∀ x ∈ Ioi a, 0 ≤ x * Real.exp (-x ^ 2 / 2) := fun x hx =>
    mul_nonneg (ha.trans (le_of_lt hx)) (Real.exp_pos _).le
  have hl : Filter.Tendsto (fun r : ℝ => -Real.exp (-r ^ 2 / 2)) Filter.atTop (nhds 0) := by
    rw [← neg_zero]
    refine Filter.Tendsto.neg (Real.tendsto_exp_atBot.comp ?_)
    have h2 : Filter.Tendsto (fun r : ℝ => r ^ 2 / 2) Filter.atTop Filter.atTop :=
      (Filter.tendsto_pow_atTop (by norm_num)).atTop_div_const (by norm_num)
    refine (Filter.tendsto_neg_atTop_atBot.comp h2).congr fun r => ?_
    simp [neg_div]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_deriv_of_nonneg' hd h0 hl)
    ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall h0)),
    integral_Ioi_of_hasDerivAt_of_nonneg' hd h0 hl]
  simp

/-- Polar coordinates: the square of the length of a normal arrow of the plane exceeds `t` with the
probability `exp (-t/2)`. -/
lemma tail {t : ℝ} (ht : 0 ≤ t) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)) {p : ℝ × ℝ | t < p.1 ^ 2 + p.2 ^ 2} =
      ENNReal.ofReal (Real.exp (-t / 2)) := by
  have hS : MeasurableSet {p : ℝ × ℝ | t < p.1 ^ 2 + p.2 ^ 2} :=
    measurableSet_lt (by fun_prop) (by fun_prop)
  have hπ := Real.pi_pos
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    prod_withDensity (measurable_gaussianPDF _ _) (measurable_gaussianPDF _ _), withDensity_apply _ hS,
    ← lintegral_indicator hS, ← Measure.volume_eq_prod, ← lintegral_comp_polarCoord_symm]
  -- in polar coordinates the integrand depends on the radius only
  have h1 : ∀ p ∈ polarCoord.target, ENNReal.ofReal p.1 •
      ({p : ℝ × ℝ | t < p.1 ^ 2 + p.2 ^ 2}.indicator
        (fun z => gaussianPDF 0 1 z.1 * gaussianPDF 0 1 z.2) (polarCoord.symm p)) =
      (Ioi √t).indicator (fun r => ENNReal.ofReal (2 * π)⁻¹ *
        ENNReal.ofReal (r * Real.exp (-r ^ 2 / 2))) p.1 := by
    rintro ⟨r, θ⟩ hp
    have hr : 0 < r := hp.1
    have h2 : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
      linear_combination r ^ 2 * Real.sin_sq_add_cos_sq θ
    have h3 : t < r ^ 2 ↔ √t < r := (Real.sqrt_lt' hr).symm
    simp only [polarCoord_symm_apply, indicator, mem_ofPred_eq, h2, h3, mem_Ioi, smul_eq_mul]
    split_ifs with h
    · rw [gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
        ← ENNReal.ofReal_mul hr.le, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
      have h4 : (√(2 * π))⁻¹ * (√(2 * π))⁻¹ = (2 * π)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
      have h5 : Real.exp (-r ^ 2 / 2) = Real.exp (-(r * Real.cos θ) ^ 2 / 2) *
          Real.exp (-(r * Real.sin θ) ^ 2 / 2) := by
        rw [← Real.exp_add]; congr 1; linear_combination h2 / 2
      rw [h5, ← h4]; ring
    · simp
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet h1]
  have h6 : (volume : Measure (ℝ × ℝ)).restrict polarCoord.target =
      (volume.restrict (Ioi 0)).prod (volume.restrict (Ioo (-π) π)) := by
    rw [Measure.prod_restrict]; rfl
  have hm : Measurable ((Ioi √t).indicator (fun r => ENNReal.ofReal (2 * π)⁻¹ *
        ENNReal.ofReal (r * Real.exp (-r ^ 2 / 2)))) :=
    Measurable.indicator (by fun_prop) measurableSet_Ioi
  rw [h6, lintegral_prod (fun p : ℝ × ℝ => (Ioi √t).indicator (fun r => ENNReal.ofReal (2 * π)⁻¹ *
    ENNReal.ofReal (r * Real.exp (-r ^ 2 / 2))) p.1) (hm.comp measurable_fst).aemeasurable]
  simp only [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    Real.volume_Ioo]
  rw [lintegral_mul_const _ hm, lintegral_indicator measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi,
    inter_eq_left.2 (Ioi_subset_Ioi (Real.sqrt_nonneg t)), lintegral_const_mul _ (by fun_prop),
    radial _ (Real.sqrt_nonneg t), Real.sq_sqrt ht, mul_right_comm,
    ← ENNReal.ofReal_mul (by positivity)]
  rw [show (2 * π)⁻¹ * (π - -π) = 1 by field_simp; ring]
  simp

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Step 3. The square of the length has the density `exp (-t/2) / 2` for `t > 0`. -/
lemma square_law {U V : Ω → ℝ} (hU : HasLaw U (gaussianReal 0 1) P)
    (hV : HasLaw V (gaussianReal 0 1) P) (h : IndepFun U V P) :
    HasLaw (fun ω => U ω ^ 2 + V ω ^ 2) (expMeasure (1 / 2)) P := by
  have hUm := hU.aemeasurable
  have hVm := hV.aemeasurable
  have hR : AEMeasurable (fun ω => U ω ^ 2 + V ω ^ 2) P := by fun_prop
  have := isProbabilityMeasure_expMeasure (r := 1 / 2) (by norm_num)
  have := (Measure.isProbabilityMeasure_map_iff hR).2 inferInstance
  refine ⟨hR, Measure.eq_of_cdf _ _ ?_⟩
  ext x
  rw [cdf_expMeasure_eq (by norm_num), cdf_eq_real, map_measureReal_apply_of_aemeasurable hR
    measurableSet_Iic]
  split_ifs with hx
  · have h1 : P ((fun ω => U ω ^ 2 + V ω ^ 2) ⁻¹' Ioi x) =
        ENNReal.ofReal (Real.exp (-x / 2)) := by
      have h2 := (indepFun_iff_map_prod_eq_prod_map_map hUm hVm).1 h
      rw [hU.map_eq, hV.map_eq] at h2
      rw [← tail hx, ← h2, Measure.map_apply_of_aemeasurable (hUm.prodMk hVm)
        (measurableSet_lt (by fun_prop) (by fun_prop))]
      rfl
    have h3 : (fun ω => U ω ^ 2 + V ω ^ 2) ⁻¹' Iic x =
        ((fun ω => U ω ^ 2 + V ω ^ 2) ⁻¹' Ioi x)ᶜ := by
      ext ω; simp
    rw [h3, probReal_compl_eq_one_sub₀ (hR.nullMeasurable measurableSet_Ioi), Measure.real, h1,
      ENNReal.toReal_ofReal (Real.exp_pos _).le]
    congr 2; ring
  · have : (fun ω => U ω ^ 2 + V ω ^ 2) ⁻¹' Iic x = ∅ := by
      ext ω
      simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
      have := sq_nonneg (U ω)
      have := sq_nonneg (V ω)
      linarith
    simp [this]

/-! ### Step 4: the integral -/

lemma exp_tail {t : ℝ} (ht : 0 ≤ t) :
    expMeasure (1 / 2) (Ioi t) = ENNReal.ofReal (Real.exp (-t / 2)) := by
  have := isProbabilityMeasure_expMeasure (r := 1 / 2) (by norm_num)
  have h := cdf_expMeasure_eq (r := 1 / 2) (by norm_num) t
  rw [ite_eq_left ht, cdf_eq_real] at h
  rw [← compl_Iic, ← ofReal_measureReal, probReal_compl_eq_one_sub measurableSet_Iic, h]
  congr 1; rw [sub_sub_cancel]; congr 1; ring

/-- `∫ exp (-t/2) / 2 * exp (-3t/2) dt = 1/4`. -/
lemma quarter {R S : Ω → ℝ} (hR : HasLaw R (expMeasure (1 / 2)) P)
    (hS : HasLaw S (expMeasure (1 / 2)) P) (h : IndepFun R S P) :
    P {ω | 3 * R ω < S ω} = 1 / 4 := by
  have := isProbabilityMeasure_expMeasure (r := 1 / 2) (by norm_num)
  have h2 := (indepFun_iff_map_prod_eq_prod_map_map hR.aemeasurable hS.aemeasurable).1 h
  rw [hR.map_eq, hS.map_eq] at h2
  have hM : MeasurableSet {p : ℝ × ℝ | 3 * p.1 < p.2} :=
    measurableSet_lt (by fun_prop) (by fun_prop)
  have h3 : P {ω | 3 * R ω < S ω} =
      ((expMeasure (1 / 2)).prod (expMeasure (1 / 2))) {p : ℝ × ℝ | 3 * p.1 < p.2} := by
    rw [← h2, Measure.map_apply_of_aemeasurable (hR.aemeasurable.prodMk hS.aemeasurable) hM]
    rfl
  rw [h3, Measure.prod_apply hM]
  have hmeas : Measurable fun r => expMeasure (1 / 2) (Prod.mk r ⁻¹' {p : ℝ × ℝ | 3 * p.1 < p.2}) :=
    measurable_measure_prodMk_left hM
  have hpdf : ∀ r, Measurable (exponentialPDF r) := fun r =>
    (measurable_exponentialPDFReal r).ennreal_ofReal
  have h4 : ∀ r : ℝ, exponentialPDF (1 / 2) r *
      expMeasure (1 / 2) (Prod.mk r ⁻¹' {p : ℝ × ℝ | 3 * p.1 < p.2}) =
        ENNReal.ofReal (1 / 4) * exponentialPDF 2 r := by
    intro r
    rcases lt_or_ge r 0 with hr | hr
    · rw [exponentialPDF_of_neg hr, exponentialPDF_of_neg hr]; simp
    · have h5 : Prod.mk r ⁻¹' {p : ℝ × ℝ | 3 * p.1 < p.2} = Ioi (3 * r) := rfl
      rw [h5, exp_tail (by positivity), exponentialPDF_of_nonneg hr, exponentialPDF_of_nonneg hr,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      rw [mul_assoc, ← Real.exp_add, ← mul_assoc]
      norm_num
      ring_nf
  calc _ = ∫⁻ r, exponentialPDF (1 / 2) r *
        expMeasure (1 / 2) (Prod.mk r ⁻¹' {p : ℝ × ℝ | 3 * p.1 < p.2}) := by
        conv_lhs => rw [show expMeasure (1 / 2) = volume.withDensity (exponentialPDF (1 / 2)) from rfl]
        exact lintegral_withDensity_eq_lintegral_mul _ (hpdf _) hmeas
    _ = 1 / 4 := by
        simp only [h4]
        rw [lintegral_const_mul _ (hpdf _), lintegral_exponentialPDF_eq_one (by norm_num), mul_one,
          ENNReal.ofReal_div_of_pos (by norm_num)]
        simp

/-- A graph has the probability `0`: an independent coordinate hits a given value with probability
`0`. -/
lemma graph_null {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ] [MeasurableEq γ]
    {W : Ω → β} {Z : Ω → γ} (hW : AEMeasurable W P)
    (hZ : AEMeasurable Z P) (h : IndepFun W Z P) (h0 : ∀ x, P.map Z {x} = 0) {f : β → γ}
    (hf : Measurable f) : P {ω | Z ω = f (W ω)} = 0 := by
  have h2 := (indepFun_iff_map_prod_eq_prod_map_map hW hZ).1 h
  have := (Measure.isProbabilityMeasure_map_iff hW).2 inferInstance
  have := (Measure.isProbabilityMeasure_map_iff hZ).2 inferInstance
  have hM : MeasurableSet {p : β × γ | p.2 = f p.1} :=
    measurableSet_eq_fun measurable_snd (hf.comp measurable_fst)
  have h3 : P {ω | Z ω = f (W ω)} = P.map (fun ω => (W ω, Z ω)) {p : β × γ | p.2 = f p.1} := by
    rw [Measure.map_apply_of_aemeasurable (hW.prodMk hZ) hM]; rfl
  rw [h3, h2, Measure.prod_apply hM]
  have h4 : ∀ w, Prod.mk w ⁻¹' {p : β × γ | p.2 = f p.1} = {f w} := fun w => rfl
  simp [h4, h0]

/-! ### Step 2: the orthogonal matrix -/

/-- The orthogonal matrix of step 2. -/
noncomputable def mat : Fin 3 → Fin 3 → ℝ :=
  ![![1 / √3, 1 / √3, 1 / √3], ![2 / √6, -1 / √6, -1 / √6], ![0, 1 / √2, -1 / √2]]

/-- The matrix, applied to the first coordinates and to the second ones, as an isometry. -/
noncomputable def rot :
    EuclideanSpace ℝ (Fin 3 × Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3 × Fin 2) where
  toFun x := toLp 2 fun p => ∑ i, mat p.1 i * x (i, p.2)
  map_add' x y := by ext p; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by ext p; simp [Finset.mul_sum, mul_left_comm]
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq]
    have h3 : (√3)⁻¹ ^ 2 = 1 / 3 := by rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have h6 : (√6)⁻¹ ^ 2 = 1 / 6 := by rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have h2 : (√2)⁻¹ ^ 2 = 1 / 2 := by rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Fintype.sum_prod_type, Fin.sum_univ_three,
      Fin.sum_univ_two, mat, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, div_eq_mul_inv]
    linear_combination ((x (0, 0) + x (1, 0) + x (2, 0)) ^ 2 +
        (x (0, 1) + x (1, 1) + x (2, 1)) ^ 2) * h3 +
      ((2 * x (0, 0) - x (1, 0) - x (2, 0)) ^ 2 + (2 * x (0, 1) - x (1, 1) - x (2, 1)) ^ 2) * h6 +
      ((x (1, 0) - x (2, 0)) ^ 2 + (x (1, 1) - x (2, 1)) ^ 2) * h2

/-- Six independent normal variables with mean `0` and variance `1`. -/
def Std (P : Measure Ω) (X : Fin 3 × Fin 2 → Ω → ℝ) : Prop :=
  iIndepFun X P ∧ ∀ p, HasLaw (X p) (gaussianReal 0 1) P

lemma std_iff {X : Fin 3 × Fin 2 → Ω → ℝ} (hX : ∀ p, AEMeasurable (X p) P) :
    Std P X ↔ P.map (fun ω p => X p ω) = Measure.pi fun _ => gaussianReal 0 1 := by
  constructor
  · rintro ⟨h1, h2⟩
    rw [(iIndepFun_iff_map_fun_eq_pi_map hX).1 h1]
    congr 1; funext p; exact (h2 p).map_eq
  · intro h
    have h2 : ∀ p, P.map (X p) = gaussianReal 0 1 := by
      intro p
      rw [← (measurePreserving_eval (fun _ : Fin 3 × Fin 2 => gaussianReal 0 1) p).map_eq, ← h,
        AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply p).aemeasurable
          (AEMeasurable.of_eval hX)]
      rfl
    refine ⟨(iIndepFun_iff_map_fun_eq_pi_map hX).2 ?_, fun p => ⟨hX p, h2 p⟩⟩
    rw [h]; congr 1; funext p; exact (h2 p).symm

/-- Step 2: the six new coordinates. -/
noncomputable def new (X : Fin 3 × Fin 2 → Ω → ℝ) (p : Fin 3 × Fin 2) (ω : Ω) : ℝ :=
  ∑ i, mat p.1 i * X (i, p.2) ω

/-- The six new coordinates are again independent and normal, because the normal law is invariant
under orthogonal maps. -/
lemma new_std {X : Fin 3 × Fin 2 → Ω → ℝ} (h : Std P X) : Std P (new X) := by
  have hX : ∀ p, AEMeasurable (X p) P := fun p => (h.2 p).aemeasurable
  have hN : ∀ p, AEMeasurable (new X p) P := fun p => by
    unfold new; fun_prop
  have hv : AEMeasurable (fun ω p => X p ω) P := AEMeasurable.of_eval hX
  rw [std_iff hN]
  have h1 := (std_iff hX).1 h
  have h2 : P.map (fun ω => toLp 2 fun p => X p ω) = stdGaussian (EuclideanSpace ℝ (Fin 3 × Fin 2)) := by
    rw [← map_pi_eq_stdGaussian, ← h1, AEMeasurable.map_map_of_aemeasurable (by fun_prop) hv]
    rfl
  have h3 := stdGaussian_map (rot.toLinearIsometryEquiv rfl)
  have h4 : AEMeasurable (fun ω => toLp 2 fun p => X p ω) P :=
    (WithLp.measurable_toLp 2 _).comp_aemeasurable hv
  rw [← h2, AEMeasurable.map_map_of_aemeasurable (by fun_prop) h4, h2, ← map_pi_eq_stdGaussian] at h3
  have h5 := congrArg (Measure.map (ofLp : EuclideanSpace ℝ (Fin 3 × Fin 2) → _)) h3
  rw [AEMeasurable.map_map_of_aemeasurable (WithLp.measurable_ofLp 2 _).aemeasurable
    ((LinearIsometryEquiv.continuous _).measurable.comp_aemeasurable h4),
    Measure.map_map (WithLp.measurable_ofLp 2 _) (WithLp.measurable_toLp 2 _)] at h5
  have h6 : (ofLp : EuclideanSpace ℝ (Fin 3 × Fin 2) → _) ∘ toLp 2 = id := rfl
  rw [h6, Measure.map_id] at h5
  rw [← h5]
  rfl

/-! ### One corner -/

/-- The three random points. -/
noncomputable def pt (X : Fin 3 × Fin 2 → Ω → ℝ) (i : Fin 3) (ω : Ω) : ℂ := ⟨X (i, 0) ω, X (i, 1) ω⟩

lemma inner_eq (a b c : ℂ) : inner ℝ (b - a) (c - a) =
    (a.re - b.re) * (a.re - c.re) + (a.im - b.im) * (a.im - c.im) := by
  rw [Complex.inner]; simp; ring

/-- Step 1. The angle at `a` is obtuse if and only if `|2a - b - c| < |b - c|`, and right if and only
if both are equal. -/
lemma step1 (a b c : ℂ) :
    ‖2 * a - b - c‖ ^ 2 - ‖b - c‖ ^ 2 = 4 * inner ℝ (b - a) (c - a) ∧
    (π / 2 < ∠ b a c ↔ ‖2 * a - b - c‖ ^ 2 < ‖b - c‖ ^ 2) ∧
    (∠ b a c = π / 2 ↔ ‖2 * a - b - c‖ ^ 2 = ‖b - c‖ ^ 2) := by
  have h : ‖2 * a - b - c‖ ^ 2 - ‖b - c‖ ^ 2 = 4 * inner ℝ (b - a) (c - a) := by
    rw [inner_eq, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp; ring
  refine ⟨h, ?_, ?_⟩
  · rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub,
      ← InnerProductGeometry.inner_neg_iff_pi_div_two_lt_angle]
    constructor <;> intro _ <;> linarith
  · rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub,
      ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
    constructor <;> intro _ <;> linarith

omit [MeasurableSpace Ω] in
/-- The squares of the lengths of `U = (2a-b-c)/√6` and of `V = (b-c)/√2`. -/
lemma lengths (X : Fin 3 × Fin 2 → Ω → ℝ) (ω : Ω) :
    ‖2 * pt X 0 ω - pt X 1 ω - pt X 2 ω‖ ^ 2 = 6 * (new X (1, 0) ω ^ 2 + new X (1, 1) ω ^ 2) ∧
    ‖pt X 1 ω - pt X 2 ω‖ ^ 2 = 2 * (new X (2, 0) ω ^ 2 + new X (2, 1) ω ^ 2) := by
  have h6 : (√6)⁻¹ ^ 2 = 1 / 6 := by rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h2 : (√2)⁻¹ ^ 2 = 1 / 2 := by rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  constructor <;>
    simp [pt, new, mat, Fin.sum_univ_three, div_eq_mul_inv]
  · linear_combination -6 * ((2 * X (0, 0) ω - X (1, 0) ω - X (2, 0) ω) ^ 2 +
      (2 * X (0, 1) ω - X (1, 1) ω - X (2, 1) ω) ^ 2) * h6
  · linear_combination -2 * ((X (1, 0) ω - X (2, 0) ω) ^ 2 + (X (1, 1) ω - X (2, 1) ω) ^ 2) * h2

lemma exp_singleton (x : ℝ) : expMeasure (1 / 2) {x} = 0 :=
  withDensity_absolutelyContinuous _ _ (Real.volume_singleton)

/-- Step 4, and the right angle of step 5, for the corner with the number `0`. -/
lemma corner {X : Fin 3 × Fin 2 → Ω → ℝ} (h : Std P X) :
    P {ω | π / 2 < ∠ (pt X 1 ω) (pt X 0 ω) (pt X 2 ω)} = 1 / 4 ∧
    P {ω | ∠ (pt X 1 ω) (pt X 0 ω) (pt X 2 ω) = π / 2} = 0 := by
  obtain ⟨hi, hl⟩ := new_std h
  have hm : ∀ p, AEMeasurable (new X p) P := fun p => (hl p).aemeasurable
  have hR := square_law (hl (1, 0)) (hl (1, 1)) (hi.indepFun (by decide))
  have hS := square_law (hl (2, 0)) (hl (2, 1)) (hi.indepFun (by decide))
  have hRS : IndepFun (fun ω => new X (1, 0) ω ^ 2 + new X (1, 1) ω ^ 2)
      (fun ω => new X (2, 0) ω ^ 2 + new X (2, 1) ω ^ 2) P :=
    (hi.indepFun_prodMk_prodMk₀ hm (1, 0) (1, 1) (2, 0) (2, 1) (by decide) (by decide) (by decide)
      (by decide)).comp (φ := fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2)
      (ψ := fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2) (by fun_prop) (by fun_prop)
  constructor
  · rw [← quarter hR hS hRS]
    congr 1; ext ω
    rw [mem_ofPred_eq, mem_ofPred_eq, (step1 _ _ _).2.1, (lengths X ω).1, (lengths X ω).2]
    constructor <;> intro _ <;> linarith
  · rw [← graph_null hR.aemeasurable hS.aemeasurable hRS
      (fun x => by rw [hS.map_eq]; exact exp_singleton x) (f := fun r => 3 * r) (by fun_prop)]
    congr 1; ext ω
    rw [mem_ofPred_eq, mem_ofPred_eq, (step1 _ _ _).2.2, (lengths X ω).1, (lengths X ω).2]
    constructor <;> intro _ <;> linarith

/-! ### Step 5 -/

omit [IsProbabilityMeasure P] in
/-- By symmetry the same holds for each order of the three points. -/
lemma Std.perm {X : Fin 3 × Fin 2 → Ω → ℝ} (h : Std P X) {σ : Fin 3 → Fin 3}
    (hσ : Function.Injective σ) : Std P fun p => X (σ p.1, p.2) :=
  ⟨h.1.precomp (g := fun p : Fin 3 × Fin 2 => (σ p.1, p.2)) (by
    rintro ⟨i, j⟩ ⟨k, l⟩ e
    simp only [Prod.mk.injEq] at e
    rw [hσ e.1, e.2]), fun p => h.2 _⟩

lemma cross_zero_of_collinear {a b c : ℂ} (h : Collinear ℝ ({a, b, c} : Set ℂ)) :
    (b.re - a.re) * (c.im - a.im) = (b.im - a.im) * (c.re - a.re) := by
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (p₀ := a) (by simp)).1 h
  obtain ⟨r, hr⟩ := hv b (by simp)
  obtain ⟨s, hs⟩ := hv c (by simp)
  rw [hr, hs]; simp; ring

/-- The three points are on one line with probability `0`. -/
lemma collinear_null {X : Fin 3 × Fin 2 → Ω → ℝ} (h : Std P X) :
    P {ω | Collinear ℝ ({pt X 0 ω, pt X 1 ω, pt X 2 ω} : Set ℂ)} = 0 := by
  have hX : ∀ p, AEMeasurable (X p) P := fun p => (h.2 p).aemeasurable
  have h0 : ∀ p x, P.map (X p) {x} = 0 := fun p x => by
    rw [(h.2 p).map_eq]
    exact gaussianReal_absolutelyContinuous 0 one_ne_zero Real.volume_singleton
  -- `a` and `b` have different first coordinates
  have h1 : P {ω | X (1, 0) ω = X (0, 0) ω} = 0 :=
    graph_null (hX _) (hX _) (h.1.indepFun (by decide)) (h0 _) measurable_id
  -- the last coordinate of `c` is independent of the others
  have h2 := h.1.indepFun_finset₀ {(0, 0), (0, 1), (1, 0), (1, 1), (2, 0)} {(2, 1)} (by decide) hX
  have hq : Measurable fun g : ({(2, 1)} : Finset (Fin 3 × Fin 2)) → ℝ => g ⟨(2, 1), by simp⟩ :=
    measurable_pi_apply _
  have h3 := h2.comp measurable_id hq
  have h4 := graph_null (AEMeasurable.of_eval fun i => hX _) (hX (2, 1)) h3 (h0 _)
    (f := fun g => g ⟨(0, 1), by simp⟩ + (g ⟨(1, 1), by simp⟩ - g ⟨(0, 1), by simp⟩) *
      (g ⟨(2, 0), by simp⟩ - g ⟨(0, 0), by simp⟩) / (g ⟨(1, 0), by simp⟩ - g ⟨(0, 0), by simp⟩))
    (by fun_prop)
  refine measure_mono_null (fun ω hω => ?_) (measure_union_null h1 h4)
  by_cases e : X (1, 0) ω = X (0, 0) ω
  · exact Or.inl e
  · right
    have h5 := cross_zero_of_collinear hω
    simp only [pt] at h5
    have h6 := sub_ne_zero.2 e
    rw [mem_ofPred_eq]
    field_simp
    linear_combination h5

/-- A triangle has at most one obtuse angle. -/
lemma not_two {a b c : ℂ} (hab : b ≠ a) (h1 : π / 2 < ∠ b a c) (h2 : π / 2 < ∠ c b a) : False := by
  have h := EuclideanGeometry.angle_add_angle_add_angle_eq_pi c hab
  have h3 := EuclideanGeometry.angle_nonneg b c a
  rw [EuclideanGeometry.angle_comm c a b, EuclideanGeometry.angle_comm a b c] at h
  linarith

/-- The points `a, b, c` are the corners of a triangle whose angle at `a` is obtuse. -/
def ObtuseAt (a b c : ℂ) : Prop := ¬ Collinear ℝ ({a, b, c} : Set ℂ) ∧ π / 2 < ∠ b a c

/-- **Certifies `geo.shapes.obtuse.proof`.** -/
theorem obtuse {X : Fin 3 → Fin 2 → Ω → ℝ} (hind : iIndepFun (fun p : Fin 3 × Fin 2 => X p.1 p.2) P)
    (hlaw : ∀ i j, HasLaw (X i j) (gaussianReal 0 1) P) {a b c : Ω → ℂ}
    (ha : ∀ ω, a ω = ⟨X 0 0 ω, X 0 1 ω⟩) (hb : ∀ ω, b ω = ⟨X 1 0 ω, X 1 1 ω⟩)
    (hc : ∀ ω, c ω = ⟨X 2 0 ω, X 2 1 ω⟩) :
    (∀ᵐ ω ∂P, ¬ Collinear ℝ ({a ω, b ω, c ω} : Set ℂ) ∧ ∠ (b ω) (a ω) (c ω) ≠ π / 2 ∧
      ∠ (c ω) (b ω) (a ω) ≠ π / 2 ∧ ∠ (a ω) (c ω) (b ω) ≠ π / 2) ∧
    P {ω | ObtuseAt (a ω) (b ω) (c ω) ∨ ObtuseAt (b ω) (c ω) (a ω) ∨
      ObtuseAt (c ω) (a ω) (b ω)} = 3 / 4 ∧
    P {ω | ObtuseAt (a ω) (b ω) (c ω)} = 1 / 4 ∧ P {ω | ObtuseAt (b ω) (c ω) (a ω)} = 1 / 4 ∧
      P {ω | ObtuseAt (c ω) (a ω) (b ω)} = 1 / 4 := by
  set Y : Fin 3 × Fin 2 → Ω → ℝ := fun p => X p.1 p.2 with hY
  have h : Std P Y := ⟨hind, fun p => hlaw _ _⟩
  obtain rfl : a = pt Y 0 := funext ha
  obtain rfl : b = pt Y 1 := funext hb
  obtain rfl : c = pt Y 2 := funext hc
  have A := corner h
  have B := corner (h.perm (σ := ![1, 2, 0]) (by decide))
  have C := corner (h.perm (σ := ![2, 0, 1]) (by decide))
  change P {ω | π / 2 < ∠ (pt Y 2 ω) (pt Y 1 ω) (pt Y 0 ω)} = 1 / 4 ∧
    P {ω | ∠ (pt Y 2 ω) (pt Y 1 ω) (pt Y 0 ω) = π / 2} = 0 at B
  change P {ω | π / 2 < ∠ (pt Y 0 ω) (pt Y 2 ω) (pt Y 1 ω)} = 1 / 4 ∧
    P {ω | ∠ (pt Y 0 ω) (pt Y 2 ω) (pt Y 1 ω) = π / 2} = 0 at C
  have N : ∀ᵐ ω ∂P, ¬ Collinear ℝ ({pt Y 0 ω, pt Y 1 ω, pt Y 2 ω} : Set ℂ) := by
    rw [ae_iff]; simpa using collinear_null h
  have p1 : ∀ ω, ({pt Y 1 ω, pt Y 2 ω, pt Y 0 ω} : Set ℂ) = {pt Y 0 ω, pt Y 1 ω, pt Y 2 ω} :=
    fun ω => by ext w; simp only [mem_insert_iff, mem_singleton_iff]; tauto
  have p2 : ∀ ω, ({pt Y 2 ω, pt Y 0 ω, pt Y 1 ω} : Set ℂ) = {pt Y 0 ω, pt Y 1 ω, pt Y 2 ω} :=
    fun ω => by ext w; simp only [mem_insert_iff, mem_singleton_iff]; tauto
  have drop : ∀ {E : Set Ω} {q : ℝ≥0∞}, P E = q →
      P {ω | ¬ Collinear ℝ ({pt Y 0 ω, pt Y 1 ω, pt Y 2 ω} : Set ℂ) ∧ ω ∈ E} = q := by
    intro E q hE
    rw [← hE]
    refine measure_congr ?_
    filter_upwards [N] with ω hω
    exact ⟨fun h => h.2, fun h => ⟨hω, h⟩⟩
  have A' : P {ω | ObtuseAt (pt Y 0 ω) (pt Y 1 ω) (pt Y 2 ω)} = 1 / 4 := drop A.1
  have B' : P {ω | ObtuseAt (pt Y 1 ω) (pt Y 2 ω) (pt Y 0 ω)} = 1 / 4 := by
    simp only [ObtuseAt, p1]; exact drop B.1
  have C' : P {ω | ObtuseAt (pt Y 2 ω) (pt Y 0 ω) (pt Y 1 ω)} = 1 / 4 := by
    simp only [ObtuseAt, p2]; exact drop C.1
  refine ⟨?_, ?_, A', B', C'⟩
  · filter_upwards [N, measure_eq_zero_iff_ae_notMem.1 A.2, measure_eq_zero_iff_ae_notMem.1 B.2,
      measure_eq_zero_iff_ae_notMem.1 C.2] with ω h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  · -- the three events exclude each other
    have hm : ∀ i, AEMeasurable (pt Y i) P := fun i => by
      have h1 : AEMeasurable (fun ω => (Y (i, 0) ω, Y (i, 1) ω)) P :=
        (h.2 _).aemeasurable.prodMk (h.2 _).aemeasurable
      exact Complex.measurableEquivRealProd.symm.measurable.comp_aemeasurable h1
    have ang : ∀ i j k, NullMeasurableSet {ω | π / 2 < ∠ (pt Y j ω) (pt Y i ω) (pt Y k ω)} P := by
      intro i j k
      have h1 : {ω | π / 2 < ∠ (pt Y j ω) (pt Y i ω) (pt Y k ω)} =
          {ω | ‖2 * pt Y i ω - pt Y j ω - pt Y k ω‖ ^ 2 < ‖pt Y j ω - pt Y k ω‖ ^ 2} := by
        ext ω; exact (step1 _ _ _).2.1
      rw [h1]
      have := hm i
      have := hm j
      have := hm k
      exact nullMeasurableSet_lt (by fun_prop) (by fun_prop)
    have ob : ∀ {E F : Set Ω}, NullMeasurableSet F P → (∀ ω, ω ∈ E ↔
        ¬ Collinear ℝ ({pt Y 0 ω, pt Y 1 ω, pt Y 2 ω} : Set ℂ) ∧ ω ∈ F) → NullMeasurableSet E P := by
      intro E F hF hE
      refine hF.congr ?_
      filter_upwards [N] with ω hω
      exact ⟨fun h => (hE ω).2 ⟨hω, h⟩, fun h => ((hE ω).1 h).2⟩
    have mB : NullMeasurableSet {ω | ObtuseAt (pt Y 1 ω) (pt Y 2 ω) (pt Y 0 ω)} P :=
      ob (ang 1 2 0) fun ω => by simp only [mem_ofPred_eq, ObtuseAt, p1]
    have mC : NullMeasurableSet {ω | ObtuseAt (pt Y 2 ω) (pt Y 0 ω) (pt Y 1 ω)} P :=
      ob (ang 2 0 1) fun ω => by simp only [mem_ofPred_eq, ObtuseAt, p2]
    have ne : ∀ {x y z : ℂ}, ¬ Collinear ℝ ({x, y, z} : Set ℂ) → y ≠ x := by
      rintro x y z h rfl
      exact h (by simpa using collinear_pair ℝ y z)
    have dBC : Disjoint {ω | ObtuseAt (pt Y 1 ω) (pt Y 2 ω) (pt Y 0 ω)}
        {ω | ObtuseAt (pt Y 2 ω) (pt Y 0 ω) (pt Y 1 ω)} :=
      Set.disjoint_left.2 fun ω h1 h2 => not_two (ne h1.1) h1.2 h2.2
    have dA : Disjoint {ω | ObtuseAt (pt Y 0 ω) (pt Y 1 ω) (pt Y 2 ω)}
        ({ω | ObtuseAt (pt Y 1 ω) (pt Y 2 ω) (pt Y 0 ω)} ∪
          {ω | ObtuseAt (pt Y 2 ω) (pt Y 0 ω) (pt Y 1 ω)}) :=
      Set.disjoint_left.2 fun ω h1 h2 => h2.elim (fun h2 => not_two (ne h1.1) h1.2 h2.2)
        fun h2 => not_two (ne h2.1) h2.2 h1.2
    have e : {ω | ObtuseAt (pt Y 0 ω) (pt Y 1 ω) (pt Y 2 ω) ∨
        ObtuseAt (pt Y 1 ω) (pt Y 2 ω) (pt Y 0 ω) ∨ ObtuseAt (pt Y 2 ω) (pt Y 0 ω) (pt Y 1 ω)} =
        {ω | ObtuseAt (pt Y 0 ω) (pt Y 1 ω) (pt Y 2 ω)} ∪
          ({ω | ObtuseAt (pt Y 1 ω) (pt Y 2 ω) (pt Y 0 ω)} ∪
            {ω | ObtuseAt (pt Y 2 ω) (pt Y 0 ω) (pt Y 1 ω)}) := rfl
    rw [e, measure_union₀ (mB.union mC) dA.aedisjoint, measure_union₀ mC dBC.aedisjoint, A', B', C']
    rw [ENNReal.div_add_div_same, ENNReal.div_add_div_same]
    norm_num

end Arche.Lessons.Next.N10Shapes.Obtuse
