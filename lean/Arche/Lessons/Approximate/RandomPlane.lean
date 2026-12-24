import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.Tactic

/-!
Step 2 of `comb.approx.goemans-williamson.proof`: a random hyperplane through the origin separates
two unit vectors with a probability proportional to their angle.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Real
open scoped RealInnerProductSpace ENNReal
namespace Arche.Lessons.Approximate.RandomPlane

/-- The law of two independent standard normal variables. -/
def plane : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)

instance : IsProbabilityMeasure plane := by unfold plane; infer_instance

/-- The density in polar coordinates, with the factor `r`; it depends only on the distance `r`. -/
def radial (r : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal r * ENNReal.ofReal ((√(2 * π))⁻¹ * (√(2 * π))⁻¹ * exp (-r ^ 2 / 2))

/-- Directions: if membership in `S` depends only on the angle, being equivalent to membership of
the angle in `T`, then the probability of `S` is a constant times the measure of `T`. -/
lemma cone {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) {T : Set ℝ} (hT : MeasurableSet T)
    (h : ∀ r φ, 0 < r → ((r * cos φ, r * sin φ) ∈ S ↔ φ ∈ T)) :
    plane S = (∫⁻ r in Ioi 0, radial r) * volume (T ∩ Ioo (-π) π) := by
  have dens : plane = volume.withDensity fun z : ℝ × ℝ => gaussianPDF 0 1 z.1 * gaussianPDF 0 1 z.2 := by
    rw [plane, gaussianReal_of_var_ne_zero _ one_ne_zero,
      prod_withDensity (measurable_gaussianPDF _ _) (measurable_gaussianPDF _ _)]
    rfl
  rw [dens, withDensity_apply _ hS, ← lintegral_indicator hS, ← lintegral_comp_polarCoord_symm]
  have point : ∀ p ∈ polarCoord.target, ENNReal.ofReal p.1 • S.indicator
      (fun z : ℝ × ℝ => gaussianPDF 0 1 z.1 * gaussianPDF 0 1 z.2) (polarCoord.symm p) =
      radial p.1 * T.indicator 1 p.2 := by
    rintro ⟨r, φ⟩ hp
    have r0 : 0 < r := hp.1
    have e : polarCoord.symm (r, φ) = (r * cos φ, r * sin φ) := rfl
    rw [e]
    by_cases hφ : φ ∈ T
    · rw [indicator_of_mem ((h r φ r0).mpr hφ), indicator_of_mem hφ, Pi.one_apply, mul_one,
        smul_eq_mul, radial]
      congr 1
      rw [gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
      congr 1
      simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
      rw [mul_mul_mul_comm, ← exp_add]
      congr 2
      have := sin_sq_add_cos_sq φ
      linear_combination (-r ^ 2 / 2) * this
    · rw [indicator_of_notMem fun hs => hφ ((h r φ r0).mp hs), indicator_of_notMem hφ]
      simp
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet point, polarCoord_target,
    Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod_mul]
  · congr 1
    rw [lintegral_indicator_one hT, Measure.restrict_apply hT]
  · unfold radial; fun_prop
  · exact (measurable_one.indicator hT).aemeasurable

/-- The direction is uniformly distributed on the circle. -/
lemma uniform {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) {T : Set ℝ} (hT : MeasurableSet T)
    (h : ∀ r φ, 0 < r → ((r * cos φ, r * sin φ) ∈ S ↔ φ ∈ T)) :
    plane.real S = volume.real (T ∩ Ioo (-π) π) / (2 * π) := by
  have all := cone MeasurableSet.univ MeasurableSet.univ (T := univ) (by simp)
  rw [measure_univ, univ_inter, Real.volume_Ioo] at all
  have p0 := pi_pos
  have all' := congrArg ENNReal.toReal all
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_one] at all'
  rw [measureReal_def, cone hS hT h, ENNReal.toReal_mul, measureReal_def]
  field_simp
  linear_combination (-(volume (T ∩ Ioo (-π) π)).toReal) * all'

/-- The directions `φ` that lie in exactly one of the open half circles around `0` and `θ`. -/
def arcs (θ : ℝ) : Set ℝ := {φ | ¬ (0 < cos φ ↔ 0 < cos (φ - θ))}

lemma measurable_arcs (θ : ℝ) : MeasurableSet (arcs θ) := by
  have a : MeasurableSet {φ : ℝ | 0 < cos φ} := measurableSet_lt (by fun_prop) (by fun_prop)
  have b : MeasurableSet {φ : ℝ | 0 < cos (φ - θ)} := measurableSet_lt (by fun_prop) (by fun_prop)
  exact (a.iff b).compl

/-- They form two arcs of the length `θ`. The circle is cut open at `-π/2`. -/
lemma two_arcs {θ : ℝ} (h0 : 0 < θ) (h1 : θ < π) :
    volume.real (arcs θ ∩ Ioo (-π) π) = 2 * θ := by
  have p0 := pi_pos
  have per : Function.Periodic ((arcs θ).indicator (1 : ℝ → ℝ)) (2 * π) := by
    intro φ
    have : φ + 2 * π ∈ arcs θ ↔ φ ∈ arcs θ := by
      simp only [arcs, mem_ofPred_eq, cos_add_two_pi]
      rw [show φ + 2 * π - θ = φ - θ + 2 * π by ring, cos_add_two_pi]
    by_cases h : φ ∈ arcs θ
    · rw [indicator_of_mem h, indicator_of_mem (this.mpr h)]; rfl
    · rw [indicator_of_notMem h, indicator_of_notMem fun h' => h (this.mp h')]
  have len (a : ℝ) : ∫ φ in a..a + 2 * π, (arcs θ).indicator (1 : ℝ → ℝ) φ =
      volume.real (arcs θ ∩ Ioc a (a + 2 * π)) := by
    rw [intervalIntegral.integral_of_le (by linarith), integral_indicator_one (measurable_arcs θ),
      measureReal_restrict_apply (measurable_arcs θ)]
  have shift := per.intervalIntegral_add_eq (-π) (-(π / 2))
  rw [len, len] at shift
  have e1 : volume.real (arcs θ ∩ Ioo (-π) π) = volume.real (arcs θ ∩ Ioc (-π) (-π + 2 * π)) := by
    rw [show -π + 2 * π = π by ring]
    exact measureReal_congr (Filter.EventuallyEqSet.inter Filter.EventuallyEqSet.rfl Ioo_ae_eq_Ioc)
  have e2 : arcs θ ∩ Ioc (-(π / 2)) (-(π / 2) + 2 * π) =
      Ioc (-(π / 2)) (θ - π / 2) ∪ Ico (π / 2) (θ + π / 2) := by
    ext φ
    simp only [mem_inter_iff, mem_union, mem_Ioc, mem_Ico]
    have c1 (h : -(π / 2) < φ ∧ φ ≤ -(π / 2) + 2 * π) : 0 < cos φ ↔ φ < π / 2 := by
      constructor
      · intro hc
        by_contra h'
        exact absurd (cos_nonpos_of_pi_div_two_le_of_le (not_lt.mp h') (by linarith [h.2])) (not_le.mpr hc)
      · exact fun h' => cos_pos_of_mem_Ioo ⟨h.1, h'⟩
    have c2 (h : -(π / 2) < φ ∧ φ ≤ -(π / 2) + 2 * π) :
        0 < cos (φ - θ) ↔ θ - π / 2 < φ ∧ φ < θ + π / 2 := by
      constructor
      · intro hc
        by_contra h'
        rw [not_and_or, not_lt, not_lt] at h'
        rcases h' with h' | h'
        · rw [← cos_neg] at hc
          exact absurd (cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith [h.1]))
            (not_le.mpr hc)
        · exact absurd (cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith [h.2]))
            (not_le.mpr hc)
      · exact fun h' => cos_pos_of_mem_Ioo ⟨by linarith [h'.1], by linarith [h'.2]⟩
    constructor
    · rintro ⟨ha, h⟩
      simp only [arcs, mem_ofPred_eq, c1 h, c2 h] at ha
      by_cases hφ : φ < π / 2
      · left
        refine ⟨h.1, ?_⟩
        by_contra h'
        exact ha ⟨fun _ => ⟨by linarith, by linarith⟩, fun _ => hφ⟩
      · right
        refine ⟨not_lt.mp hφ, ?_⟩
        by_contra h'
        exact ha ⟨fun h => absurd h hφ, fun h => absurd h.2 h'⟩
    · intro h
      have r : -(π / 2) < φ ∧ φ ≤ -(π / 2) + 2 * π := by
        rcases h with h | h <;> constructor <;> linarith [h.1, h.2]
      refine ⟨?_, r⟩
      simp only [arcs, mem_ofPred_eq, c1 r, c2 r]
      rcases h with h | h
      · intro h'
        have := (h'.mp (by linarith [h.2])).1
        linarith [h.2]
      · intro h'
        have := h'.mpr ⟨by linarith [h.1], h.2⟩
        linarith [h.1]
  rw [e1, shift, e2, measureReal_union _ measurableSet_Ico, Real.volume_real_Ioc_of_le (by linarith),
    Real.volume_real_Ico_of_le (by linarith)]
  · ring
  · rw [disjoint_left]
    intro φ h h'
    linarith [h.2, h'.1]

/-- Two independent standard normal variables: the vectors with the angles `0` and `θ`. -/
lemma plane_angle {θ : ℝ} (h0 : 0 < θ) (h1 : θ < π) :
    plane.real {z | ¬ (0 < z.1 ↔ 0 < cos θ * z.1 + sin θ * z.2)} = θ / π := by
  have a : MeasurableSet {z : ℝ × ℝ | 0 < z.1} := measurableSet_lt (by fun_prop) (by fun_prop)
  have b : MeasurableSet {z : ℝ × ℝ | 0 < cos θ * z.1 + sin θ * z.2} :=
    measurableSet_lt (by fun_prop) (by fun_prop)
  refine (uniform (a.iff b).compl (measurable_arcs θ) ?_).trans ?_
  rotate_left
  · rw [two_arcs h0 h1]
    have := pi_pos; field_simp
  · intro r φ hr
    have e : cos θ * (r * cos φ) + sin θ * (r * sin φ) = r * cos (φ - θ) := by
      rw [cos_sub]; ring
    simp only [arcs, mem_compl_iff, mem_ofPred_eq, e, mul_pos_iff_of_pos_left hr]

variable {ι : Type*} [Fintype ι]

/-- The law of a vector with independent standard normal coordinates. -/
def law (ι : Type*) [Fintype ι] : Measure (ι → ℝ) := Measure.pi fun _ => gaussianReal 0 1

instance : IsProbabilityMeasure (law ι) := by unfold law; infer_instance

/-- The inner product of the random vector with `u`. -/
def dot (g : ι → ℝ) (u : EuclideanSpace ℝ ι) : ℝ := ∑ i, g i * u i

lemma dot_eq (g : ι → ℝ) (u : EuclideanSpace ℝ ι) : dot g u = ⟪u, WithLp.toLp 2 g⟫ := by
  simp [dot, PiLp.inner_apply]

@[fun_prop]
lemma measurable_dot (u : EuclideanSpace ℝ ι) : Measurable fun g : ι → ℝ => dot g u := by
  unfold dot; fun_prop

local notation "Γ" => stdGaussian (EuclideanSpace ℝ ι)

/-- `⟨g, e⟩` is standard normal for a unit vector `e`. -/
lemma law_one {e : EuclideanSpace ℝ ι} (he : ‖e‖ = 1) :
    (Γ).map (fun x => ⟪e, x⟫) = gaussianReal 0 1 := by
  have h := IsGaussian.map_eq_gaussianReal (μ := Γ) (innerSL ℝ e)
  rw [integral_strongDual_stdGaussian, variance_dual_stdGaussian, innerSL_apply_norm, he] at h
  simpa using h

/-- `⟨g, e₁⟩` and `⟨g, e₂⟩` are Gaussian and uncorrelated, so they are distributed like two
independent standard normal variables. -/
lemma law_two {e₁ e₂ : EuclideanSpace ℝ ι} (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1) (h : ⟪e₁, e₂⟫ = 0) :
    (Γ).map (fun x => (⟪e₁, x⟫, ⟪e₂, x⟫)) = plane := by
  have gauss : HasGaussianLaw (fun x : EuclideanSpace ℝ ι => (⟪e₁, x⟫, ⟪e₂, x⟫)) Γ :=
    (IsGaussian.hasGaussianLaw_id (μ := Γ)).map ((innerSL ℝ e₁).prod (innerSL ℝ e₂))
  have cov : cov[fun x : EuclideanSpace ℝ ι => ⟪e₁, x⟫, fun x => ⟪e₂, x⟫; Γ] = 0 := by
    rw [← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id, covarianceBilin_stdGaussian]
    exact h
  have ind := gauss.indepFun_of_covariance_eq_zero cov
  rw [ind.map_prod_eq_prod_map_map (by fun_prop) (by fun_prop), law_one h1, law_one h2, plane]

/-- Step 2: the numbers `⟨g,u⟩` and `⟨g,v⟩` have different signs with probability `θ/π`. -/
theorem separated {u v : EuclideanSpace ℝ ι} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    (law ι).real {g | ¬ (0 < dot g u ↔ 0 < dot g v)} = InnerProductGeometry.angle u v / π := by
  have mu : Measurable fun x : EuclideanSpace ℝ ι => ⟪u, x⟫ := by fun_prop
  have mv : Measurable fun x : EuclideanSpace ℝ ι => ⟪v, x⟫ := by fun_prop
  have mS : MeasurableSet {x : EuclideanSpace ℝ ι | ¬ (0 < ⟪u, x⟫ ↔ 0 < ⟪v, x⟫)} :=
    ((measurableSet_lt measurable_const mu).iff (measurableSet_lt measurable_const mv)).compl
  have move : (law ι).real {g | ¬ (0 < dot g u ↔ 0 < dot g v)} =
      (Γ).real {x | ¬ (0 < ⟪u, x⟫ ↔ 0 < ⟪v, x⟫)} := by
    rw [← map_pi_eq_stdGaussian, map_measureReal_apply (by fun_prop) mS]
    simp only [dot_eq]; rfl
  rw [move]
  set θ := InnerProductGeometry.angle u v with hθ
  have c : cos θ = ⟪u, v⟫ := by rw [hθ, InnerProductGeometry.cos_angle, hu, hv]; simp
  rcases (InnerProductGeometry.angle_nonneg u v).eq_or_lt with h0 | h0
  · -- `v = u`
    rw [← hθ] at h0
    rw [← h0, cos_zero] at c
    obtain rfl := (inner_eq_one_iff_of_norm_eq_one hu hv).mp c.symm
    rw [← h0]; simp
  rcases (InnerProductGeometry.angle_le_pi u v).eq_or_lt with h1 | h1
  · -- `v = -u`
    rw [← hθ] at h1
    rw [h1, cos_pi] at c
    have e : v = -u := by
      rw [(inner_eq_neg_one_iff_of_norm_eq_one hu hv).mp c.symm, neg_neg]
    subst e
    rw [h1, div_self pi_pos.ne']
    have null : Γ {x | ⟪u, x⟫ = 0} = 0 := by
      have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
      have h : (Γ).map (fun x => ⟪u, x⟫) {0} = 0 := by rw [law_one hu]; exact measure_singleton 0
      rwa [Measure.map_apply mu (measurableSet_singleton 0)] at h
    have full : {x : EuclideanSpace ℝ ι | ¬ (0 < ⟪u, x⟫ ↔ 0 < ⟪-u, x⟫)} =ᵐ[Γ] univ := by
      rw [ae_eq_univ]
      refine measure_mono_null (fun x hx => ?_) null
      simp only [mem_compl_iff, mem_ofPred_eq, not_not, inner_neg_left] at hx ⊢
      rcases lt_trichotomy ⟪u, x⟫ 0 with h | h | h
      · linarith [hx.mpr (by linarith)]
      · exact h
      · linarith [hx.mp h]
    rw [measureReal_congr full]; simp
  -- the vectors `e₁ = u` and `e₂`
  rw [← hθ] at h0 h1
  have s0 : 0 < sin θ := sin_pos_of_pos_of_lt_pi h0 h1
  let w := (sin θ)⁻¹ • (v - cos θ • u)
  have v' : v = cos θ • u + sin θ • w := by
    simp only [w]; rw [smul_smul, mul_inv_cancel₀ s0.ne', one_smul]; abel
  have uu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  have uw : ⟪u, w⟫ = 0 := by
    simp only [w]; rw [inner_smul_right, inner_sub_right, inner_smul_right, uu, ← c]; ring
  have nw : ‖w‖ = 1 := by
    have h : ⟪v, v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hv]; norm_num
    rw [v'] at h
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, uu, uw,
      real_inner_comm u w, RCLike.conj_to_real] at h
    have : sin θ ^ 2 * (⟪w, w⟫ - 1) = 0 := by linear_combination h - sin_sq_add_cos_sq θ
    have : ⟪w, w⟫ = 1 := by
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h (by positivity)
      · linarith
    rw [real_inner_self_eq_norm_sq] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg w) two_ne_zero).mp this
  rw [← plane_angle h0 h1, ← law_two hu nw uw]
  have a : MeasurableSet {z : ℝ × ℝ | 0 < z.1} := measurableSet_lt (by fun_prop) (by fun_prop)
  have b : MeasurableSet {z : ℝ × ℝ | 0 < cos θ * z.1 + sin θ * z.2} :=
    measurableSet_lt (by fun_prop) (by fun_prop)
  refine Eq.trans ?_ (map_measureReal_apply (by fun_prop) (a.iff b).compl).symm
  congr 1
  ext x
  have : ⟪v, x⟫ = cos θ * ⟪u, x⟫ + sin θ * ⟪w, x⟫ := by
    conv_lhs => rw [v']
    rw [inner_add_left, inner_smul_left, inner_smul_left]; simp
  simp only [mem_ofPred_eq, mem_preimage, this]
  exact Iff.rfl

end Arche.Lessons.Approximate.RandomPlane
