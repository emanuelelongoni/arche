import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic

/-!
The means `f_δ(x) = E(f(x+δX))` of a Lipschitz function, for a standard Gaussian vector `X`: they are
continuously differentiable, satisfy the same Lipschitz condition and tend to `f` uniformly.
This is the last step of `prob.concentration.gaussian.proof`.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Real
open scoped RealInnerProductSpace
namespace Arche.Lessons.Concentration.GaussianSmoothing

/-- The Euclidean space of dimension `n`. -/
abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n : ℕ}

/-- The density of a standard Gaussian vector. -/
def ρ (z : V n) : ℝ := (√(2 * π))⁻¹ ^ n * exp (-(‖z‖ ^ 2 / 2))

lemma ρ_nonneg (z : V n) : 0 ≤ ρ z := by unfold ρ; positivity

lemma continuous_ρ : Continuous (ρ : V n → ℝ) := by unfold ρ; fun_prop

lemma ρ_eq (x : Fin n → ℝ) : ρ (WithLp.toLp 2 x) = ∏ i, gaussianPDFReal 0 1 (x i) := by
  simp only [ρ, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← exp_sum]
  rw [EuclideanSpace.norm_sq_eq]
  simp only [norm_eq_abs, sq_abs, ← Finset.sum_div, Finset.sum_neg_distrib, neg_div]

/-- The product of the one-dimensional laws has the product of the densities as its density. -/
lemma pi_density : (Measure.pi fun _ : Fin n => gaussianReal 0 1) =
    volume.withDensity fun x => ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (x i)) := by
  refine Measure.pi_eq fun s hs => ?_
  have pos (x : Fin n → ℝ) : 0 ≤ ∏ i, gaussianPDFReal 0 1 (x i) :=
    Finset.prod_nonneg fun i _ => gaussianPDFReal_nonneg _ _ _
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), volume_pi, Measure.restrict_pi_pi]
  have int : Integrable (fun x : Fin n → ℝ => ∏ i, gaussianPDFReal 0 1 (x i))
      (Measure.pi fun i => volume.restrict (s i)) :=
    Integrable.fintype_prod fun i => (integrable_gaussianPDFReal 0 1).restrict
  rw [← ofReal_integral_eq_lintegral_ofReal int (Filter.Eventually.of_forall pos),
    integral_fintype_prod_eq_prod, ENNReal.ofReal_prod_of_nonneg fun i _ =>
      integral_nonneg fun x => gaussianPDFReal_nonneg _ _ _]
  exact Finset.prod_congr rfl fun i _ => (gaussianReal_apply_eq_integral 0 one_ne_zero (s i)).symm

lemma mean_density (G : V n → ℝ) : ∫ z, G z ∂stdGaussian (V n) = ∫ z, ρ z * G z := by
  have vol := PiLp.volume_preserving_toLp (Fin n)
  rw [← map_pi_eq_stdGaussian]
  change ∫ z, G z ∂Measure.map (MeasurableEquiv.toLp 2 (Fin n → ℝ)) _ = _
  rw [(MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding.integral_map,
    pi_density, integral_withDensity_eq_integral_toReal_smul,
    ← vol.integral_comp (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [smul_eq_mul]
    rw [ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ => gaussianPDFReal_nonneg _ _ _), ρ_eq]
    rfl
  · exact ENNReal.measurable_ofReal.comp (Finset.measurable_prod _ fun i _ =>
      (measurable_gaussianPDFReal 0 1).comp (measurable_pi_apply i))
  · exact Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top

lemma integrable_bell {b : ℝ} (hb : 0 < b) (y : V n) :
    Integrable fun u : V n => exp (-(b * ‖u - y‖ ^ 2)) := by
  have := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := V n) (b := (b : ℂ))
    (by simpa using hb) 0 0).norm
  have h : Integrable fun u : V n => exp (-(b * ‖u‖ ^ 2)) := by
    refine this.congr (Filter.Eventually.of_forall fun u => ?_)
    simp only [Complex.norm_exp]
    congr 1
    simp [← Complex.ofReal_pow]
  exact h.comp_sub_right y

/-- The bound near `y₀` for the integrand and its derivative. -/
lemma dominate {h : V n → ℝ} {C : ℝ} (hC : 0 ≤ C) (growth : ∀ u, |h u| ≤ C * (1 + ‖u‖)) {y₀ y : V n}
    (hy : ‖y - y₀‖ ≤ 1) (u : V n) :
    |ρ (u - y) * h u| * (1 + ‖u - y‖) ≤
      (√(2 * π))⁻¹ ^ n * C * (1 + ‖y₀‖) * 32 * exp (1 / 2) * exp (-(1 / 8 * ‖u - y₀‖ ^ 2)) := by
  set w := ‖u - y₀‖ with hw
  have w0 : 0 ≤ w := norm_nonneg _
  have a1 : ‖u - y‖ ≤ w + 1 := by
    have : u - y = (u - y₀) - (y - y₀) := by abel
    rw [this]; exact (norm_sub_le _ _).trans (by linarith)
  have a2 : w ≤ ‖u - y‖ + 1 := by
    have : u - y₀ = (u - y) + (y - y₀) := by abel
    rw [hw, this]; exact (norm_add_le _ _).trans (by linarith)
  have a3 : ‖u‖ ≤ w + ‖y₀‖ := by
    have : u = (u - y₀) + y₀ := by abel
    calc ‖u‖ = ‖(u - y₀) + y₀‖ := by rw [← this]
      _ ≤ _ := norm_add_le _ _
  have a4 : w ^ 2 / 2 - 1 ≤ ‖u - y‖ ^ 2 := by
    nlinarith [sq_nonneg (w - 2), sq_nonneg (‖u - y‖ - 1), norm_nonneg (u - y), sq_nonneg (‖u-y‖ - w + 1)]
  have e1 : exp (-(‖u - y‖ ^ 2 / 2)) ≤ exp (1 / 2) * exp (-(1 / 4 * w ^ 2)) := by
    rw [← exp_add]; exact exp_le_exp.mpr (by linarith)
  have e2 : (1 + w) * (2 + w) ≤ 32 * exp (1 / 8 * w ^ 2) := by
    have := add_one_le_exp (1 / 8 * w ^ 2)
    nlinarith [sq_nonneg (w - 1)]
  have e3 : exp (-(1 / 4 * w ^ 2)) * exp (1 / 8 * w ^ 2) = exp (-(1 / 8 * w ^ 2)) := by
    rw [← exp_add]; congr 1; ring
  have b1 : 1 + ‖u‖ ≤ (1 + ‖y₀‖) * (1 + w) := by nlinarith [norm_nonneg y₀, mul_nonneg w0 (norm_nonneg y₀)]
  have c0 : 0 ≤ (√(2 * π))⁻¹ ^ n := by positivity
  rw [abs_mul, abs_of_nonneg (ρ_nonneg _), ρ]
  calc (√(2 * π))⁻¹ ^ n * exp (-(‖u - y‖ ^ 2 / 2)) * |h u| * (1 + ‖u - y‖)
      ≤ (√(2 * π))⁻¹ ^ n * (exp (1 / 2) * exp (-(1 / 4 * w ^ 2))) *
          (C * ((1 + ‖y₀‖) * (1 + w))) * (1 + (w + 1)) := by
        gcongr
        exact (growth u).trans (mul_le_mul_of_nonneg_left b1 hC)
    _ = (√(2 * π))⁻¹ ^ n * C * (1 + ‖y₀‖) * exp (1 / 2) * exp (-(1 / 4 * w ^ 2)) *
          ((1 + w) * (2 + w)) := by ring
    _ ≤ (√(2 * π))⁻¹ ^ n * C * (1 + ‖y₀‖) * exp (1 / 2) * exp (-(1 / 4 * w ^ 2)) *
          (32 * exp (1 / 8 * w ^ 2)) := by gcongr
    _ = _ := by rw [← e3]; ring

/-- Differentiation under the integral sign. -/
lemma smooth {h : V n → ℝ} (hc : Continuous h) {C : ℝ} (hC : 0 ≤ C)
    (growth : ∀ u, |h u| ≤ C * (1 + ‖u‖)) :
    ContDiff ℝ 1 fun y : V n => ∫ u, ρ (u - y) * h u := by
  let F' : V n → V n → V n →L[ℝ] ℝ := fun y u => (ρ (u - y) * h u) • innerSL ℝ (u - y)
  have cont (u : V n) : Continuous fun y => F' y u := by
    have := continuous_ρ (n := n); fun_prop
  have contu (y : V n) : Continuous (F' y) := by
    have := continuous_ρ (n := n); fun_prop
  have contF (y : V n) : Continuous fun u => ρ (u - y) * h u := by
    have := continuous_ρ (n := n); fun_prop
  let B : V n → V n → ℝ := fun y₀ u =>
    (√(2 * π))⁻¹ ^ n * C * (1 + ‖y₀‖) * 32 * exp (1 / 2) * exp (-(1 / 8 * ‖u - y₀‖ ^ 2))
  have hB (y₀ : V n) : Integrable (B y₀) := (integrable_bell (by norm_num) y₀).const_mul _
  have bd {y₀ y : V n} (hy : y ∈ Metric.ball y₀ 1) (u : V n) : ‖F' y u‖ ≤ B y₀ u := by
    refine le_trans ?_ (dominate hC growth (mem_ball_iff_norm.mp hy).le u)
    rw [norm_smul, innerSL_apply_norm, norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  have bd0 (y₀ u : V n) : ‖ρ (u - y₀) * h u‖ ≤ B y₀ u := by
    refine le_trans ?_ (dominate (y₀ := y₀) (y := y₀) hC growth (by simp) u)
    exact le_mul_of_one_le_right (abs_nonneg _) (by linarith [norm_nonneg (u - y₀)])
  have deriv (y u : V n) : HasFDerivAt (fun y => ρ (u - y) * h u) (F' y u) y := by
    have h1 : HasFDerivAt (fun y : V n => u - y) (-ContinuousLinearMap.id ℝ (V n)) y :=
      (hasFDerivAt_id y).const_sub u
    have h2 := ((h1.norm_sq.mul_const (1 / 2 : ℝ)).neg.exp.const_mul
      ((√(2 * π))⁻¹ ^ n)).mul_const (h u)
    convert h2 using 1
    · funext y; simp only [ρ]; congr 4; ring
    · ext v
      have e : -(‖u - y‖ ^ 2 / 2) = -(‖u - y‖ ^ 2 * (1 / 2)) := by ring
      simp [F', ρ, e]
      ring
  refine contDiff_one_iff_hasFDerivAt.mpr ⟨fun y => ∫ u, F' y u, ?_, fun y₀ => ?_⟩
  · refine continuous_iff_continuousAt.mpr fun y₀ => ?_
    refine continuousAt_of_dominated (Filter.Eventually.of_forall fun y =>
      (contu y).aestronglyMeasurable) ?_ (hB y₀)
      (Filter.Eventually.of_forall fun u => (cont u).continuousAt)
    filter_upwards [Metric.ball_mem_nhds y₀ one_pos] with y hy
    exact Filter.Eventually.of_forall (bd hy)
  · exact hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds y₀ one_pos)
      (Filter.Eventually.of_forall fun y => (contF y).aestronglyMeasurable)
      ((hB y₀).mono' (contF y₀).aestronglyMeasurable (Filter.Eventually.of_forall (bd0 y₀)))
      (contu y₀).aestronglyMeasurable
      (Filter.Eventually.of_forall fun u y hy => bd hy u) (hB y₀)
      (Filter.Eventually.of_forall fun u y _ => deriv y u)

variable {f : V n → ℝ} {L : ℝ}

/-- The mean value `f_δ(x) = E(f(x+δX))`. -/
def average (f : V n → ℝ) (δ : ℝ) (x : V n) : ℝ := ∫ z, f (x + δ • z) ∂stdGaussian (V n)

lemma continuous_of_lipschitz (hf : ∀ x y, |f x - f y| ≤ L * ‖x - y‖) : Continuous f :=
  (LipschitzWith.of_dist_le' (K := L) fun x y => by
    rw [dist_eq_norm, dist_eq_norm]; exact hf x y).continuous

lemma integrable_norm : Integrable (fun z : V n => ‖z‖) (stdGaussian (V n)) :=
  (IsGaussian.integrable_id (μ := stdGaussian (V n))).norm

lemma integrable_shift (hf : ∀ x y, |f x - f y| ≤ L * ‖x - y‖) (δ : ℝ) (x : V n) :
    Integrable (fun z => f (x + δ • z)) (stdGaussian (V n)) := by
  have hc := continuous_of_lipschitz hf
  refine Integrable.mono' ((integrable_const |f x|).add (integrable_norm.const_mul (L * |δ|)))
    (by fun_prop : Continuous fun z : V n => f (x + δ • z)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => ?_)
  have := hf (x + δ • z) x
  rw [add_sub_cancel_left, norm_smul, norm_eq_abs, ← mul_assoc] at this
  simp only [Pi.add_apply, norm_eq_abs]
  linarith [abs_sub_abs_le_abs_sub (f (x + δ • z)) (f x)]

lemma average_contDiff (hL : 0 ≤ L) (hf : ∀ x y, |f x - f y| ≤ L * ‖x - y‖) {δ : ℝ} (hδ : 0 < δ) :
    ContDiff ℝ 1 (average f δ) := by
  have hc := continuous_of_lipschitz hf
  have e (x : V n) : average f δ x = ∫ u, ρ (u - δ⁻¹ • x) * f (δ • u) := by
    rw [average, mean_density, ← integral_sub_right_eq_self _ (δ⁻¹ • x)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    simp only [smul_sub, smul_inv_smul₀ hδ.ne', add_sub_cancel]
  have growth (u : V n) : |f (δ • u)| ≤ (|f 0| + L * δ) * (1 + ‖u‖) := by
    have h := hf (δ • u) 0
    rw [sub_zero, norm_smul, norm_of_nonneg hδ.le] at h
    have := abs_sub_abs_le_abs_sub (f (δ • u)) (f 0)
    nlinarith [mul_nonneg (abs_nonneg (f 0)) (norm_nonneg u), mul_nonneg hL hδ.le]
  have := smooth (h := fun u => f (δ • u)) (by fun_prop) (by positivity) growth
  rw [show average f δ = (fun y : V n => ∫ u, ρ (u - y) * f (δ • u)) ∘ fun x => δ⁻¹ • x from funext e]
  exact this.comp (contDiff_const_smul _)

lemma average_lipschitz (hf : ∀ x y, |f x - f y| ≤ L * ‖x - y‖) (δ : ℝ) (x y : V n) :
    |average f δ x - average f δ y| ≤ L * ‖x - y‖ := by
  rw [average, average, ← integral_sub (integrable_shift hf δ x) (integrable_shift hf δ y)]
  have := norm_integral_le_of_norm_le_const (μ := stdGaussian (V n))
    (f := fun z => f (x + δ • z) - f (y + δ • z)) (C := L * ‖x - y‖)
    (Filter.Eventually.of_forall fun z => by simpa using hf (x + δ • z) (y + δ • z))
  simpa using this

lemma average_near (hf : ∀ x y, |f x - f y| ≤ L * ‖x - y‖) {δ : ℝ} (hδ : 0 ≤ δ) (x : V n) :
    |average f δ x - f x| ≤ L * δ * ∫ z, ‖z‖ ∂stdGaussian (V n) := by
  have e : average f δ x - f x = ∫ z, (f (x + δ • z) - f x) ∂stdGaussian (V n) := by
    rw [integral_sub (integrable_shift hf δ x) (integrable_const _)]; simp [average]
  rw [e, ← integral_const_mul, ← norm_eq_abs]
  refine norm_integral_le_of_norm_le (integrable_norm.const_mul _)
    (Filter.Eventually.of_forall fun z => ?_)
  have := hf (x + δ • z) x
  rwa [add_sub_cancel_left, norm_smul, norm_of_nonneg hδ, ← mul_assoc] at this

end Arche.Lessons.Concentration.GaussianSmoothing
