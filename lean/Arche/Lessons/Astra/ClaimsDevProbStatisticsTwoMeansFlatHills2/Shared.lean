import Mathlib
import Arche.Lessons.Astra.ClaimsDevProbStatisticsTwoMeansFlatHills2.Risk

/-! Use the product normal law of the two existing certificates, in the Euclidean norm. -/

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevProbStatisticsTwoMeansFlatHills2.Shared

open MeasureTheory ProbabilityTheory Set Metric Filter
open scoped Topology ENNReal RealInnerProductSpace

set_option maxHeartbeats 600000

open Arche.Lessons.Statistics.SteinParadox

abbrev V (d : ℕ) := EuclideanSpace ℝ (Fin d)
variable {d : ℕ}

def observe (t : V d) : Measure (V d) :=
  (law t.ofLp 1).map (WithLp.toLp 2)

instance (t : V d) : IsProbabilityMeasure (observe t) :=
  (Measure.isProbabilityMeasure_map_iff (WithLp.measurable_toLp _ _).aemeasurable).mpr inferInstance

def pdf (t x : V d) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ ^ d * Real.exp ((-(1/2 : ℝ)) * ‖x - t‖ ^ 2)

lemma pdf_pos (t x : V d) : 0 < pdf t x := by unfold pdf; positivity

lemma pdf_cont : Continuous (fun p : V d × V d => pdf p.1 p.2) := by
  unfold pdf; fun_prop

lemma pdf_meas (t : V d) : Measurable (fun x => ENNReal.ofReal (pdf t x)) := by
  unfold pdf; fun_prop

lemma pdf_prod (t : V d) (x : Fin d → ℝ) :
    pdf t (WithLp.toLp 2 x) = ∏ i, gaussianPDFReal (t i) 1 (x i) := by
  simp only [pdf, EuclideanSpace.real_norm_sq_eq, PiLp.sub_apply,
    gaussianPDFReal_def, NNReal.coe_one, mul_one, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_sum, Finset.mul_sum]
  congr 2
  exact Finset.sum_congr rfl fun i _ => by ring

lemma product_density (t : V d) :
    law t.ofLp 1 = volume.withDensity (fun x => ENNReal.ofReal (pdf t (WithLp.toLp 2 x))) := by
  simp only [law, normal, one_pow, Real.toNNReal_one]
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  simp_rw [pdf_prod, gaussianReal_apply_eq_integral _ one_ne_zero]
  let μ (i : Fin d) : Measure ℝ := volume.restrict (s i)
  have hc : Integrable (fun x : Fin d → ℝ => ∏ i, gaussianPDFReal (t i) 1 (x i)) (Measure.pi μ) :=
    Integrable.fintype_prod (f := fun i => gaussianPDFReal (t i) 1)
      (fun i => (integrable_gaussianPDFReal _ _).restrict)
  rw [show (volume : Measure (Fin d → ℝ)) = Measure.pi (fun _ => volume) by rfl,
    Measure.restrict_pi_pi, ← ofReal_integral_eq_lintegral_ofReal hc
      (.of_forall fun x => Finset.prod_nonneg (fun _ _ => gaussianPDFReal_nonneg _ _ _)),
    integral_fintype_prod_eq_prod (fun i => gaussianPDFReal (t i) 1),
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => integral_nonneg (gaussianPDFReal_nonneg _ _))]

lemma density (t : V d) : observe t = volume.withDensity (fun x => ENNReal.ofReal (pdf t x)) := by
  ext s hs
  rw [observe, Measure.map_apply (WithLp.measurable_toLp _ _) hs, product_density,
    withDensity_apply _ ((WithLp.measurable_toLp _ _) hs), withDensity_apply _ hs]
  conv_rhs => rw [← (PiLp.volume_preserving_toLp (Fin d)).map_eq,
    setLIntegral_map hs (pdf_meas t) (WithLp.measurable_toLp _ _)]

lemma ae_observe {p : V d → Prop} (t : V d) : (∀ᵐ x ∂observe t, p x) ↔ ∀ᵐ x, p x := by
  rw [density, ae_withDensity_iff (pdf_meas t)]
  exact ⟨fun h => h.mono (fun x hx => hx (ENNReal.ofReal_pos.mpr (pdf_pos _ _)).ne'),
    fun h => h.mono (fun _ hx _ => hx)⟩

lemma expectation (t : V d) (g : V d → ℝ) :
    ∫ x, g x ∂observe t = ∫ x, pdf t x * g x := by
  rw [density, integral_withDensity_eq_integral_toReal_smul (pdf_meas t)
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (pdf_pos _ _).le, smul_eq_mul]

lemma finite_iff (t : V d) (g : V d → ℝ) :
    Integrable g (observe t) ↔ Integrable (fun x => pdf t x * g x) := by
  rw [density, integrable_withDensity_iff_integrable_smul' (pdf_meas t)
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (pdf_pos _ _).le, smul_eq_mul]

def cost (δ : V d → V d) (t : V d) := ∫ x, ‖δ x - t‖ ^ 2 ∂observe t
def gain (δ : V d → V d) (t : V d) := d - cost δ t
def FiniteRisk (δ : V d → V d) := ∀ t, Integrable (fun x => ‖δ x - t‖ ^ 2) (observe t)
def Safe (δ : V d → V d) := Measurable δ ∧ FiniteRisk δ ∧ ∀ t, cost δ t ≤ d
def energy (u : V d → ℝ) := ∫ t, ‖gradient u t‖ ^ 2
def halfway (δ : V d → V d) (x : V d) := x + (1/2 : ℝ) • (δ x - x)

lemma embedding : MeasurableEmbedding (@WithLp.toLp 2 (Fin d → ℝ)) :=
  (MeasurableEquiv.toLp _ _).measurableEmbedding

lemma risk_id (t : V d) : cost id t = d := by
  rw [cost, observe, embedding.integral_map]
  simpa [EuclideanSpace.real_norm_sq_eq] using (plain t.ofLp 1).2

lemma safe_id : Safe (id : V d → V d) := by
  refine ⟨measurable_id, fun t => ?_, fun t => (risk_id t).le⟩
  rw [observe, embedding.integrable_map_iff]
  simpa [Function.comp_def, EuclideanSpace.real_norm_sq_eq] using (plain t.ofLp 1).1

end Arche.Lessons.Astra.ClaimsDevProbStatisticsTwoMeansFlatHills2.Shared
