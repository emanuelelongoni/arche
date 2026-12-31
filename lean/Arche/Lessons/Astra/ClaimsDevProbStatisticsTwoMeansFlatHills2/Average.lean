import Arche.Lessons.Astra.ClaimsDevProbStatisticsTwoMeansFlatHills2.Parts
import Arche.Lessons.Astra.ClaimsDevProbStatisticsTwoMeansFlatHills2.Middle

/-! Exchange the two integrals using nonnegative losses with finite weighted integral. -/

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevProbStatisticsTwoMeansFlatHills2.Average

open MeasureTheory hiding pdf
open ProbabilityTheory Set Metric Filter
open scoped Topology ENNReal RealInnerProductSpace

set_option maxHeartbeats 600000

open Arche.Lessons.Astra.ClaimsDevProbStatisticsTwoMeansFlatHills2.Shared
variable {d : ℕ}

open Parts
variable {δ : V d → V d} {u : V d → ℝ}

lemma int_loss (h : Safe δ) (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u) :
    Integrable (fun t => cost δ t * u t ^ 2) := by
  have hm := h.1
  have hme : StronglyMeasurable (cost δ) := by
    have e : cost δ = fun t => ∫ x, pdf t x * ‖δ x - t‖ ^ 2 :=
      funext fun t => expectation _ _
    rw [e]
    have m : Measurable (fun p : V d × V d => pdf p.1 p.2 * ‖δ p.2 - p.1‖ ^ 2) :=
      pdf_cont.measurable.mul (by fun_prop)
    exact m.stronglyMeasurable.integral_prod_right' (ν := volume)
  have hi : Integrable (fun t => u t ^ 2) := (hu.continuous.pow 2).integrable_of_hasCompactSupport (sq_support hc)
  refine (hi.const_mul (d : ℝ)).mono'
    (hme.mul (hu.continuous.pow 2).stronglyMeasurable).aestronglyMeasurable (.of_forall fun t => ?_)
  have nn : 0 ≤ cost δ t := integral_nonneg fun _ => sq_nonneg _
  rw [Real.norm_of_nonneg (mul_nonneg nn (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_right (h.2.2 t) (sq_nonneg _)

lemma int_x (u : V d → ℝ) (δ : V d → V d) (t : V d) :
    (∫ x, weighted u x (δ x) t) = cost δ t * u t ^ 2 := by
  rw [cost, expectation, ← integral_mul_const]
  exact integral_congr_ae (.of_forall fun x => by unfold weighted; ring)

lemma fubini (h : Safe δ) (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u) :
    Integrable (fun x => ∫ t, weighted u x (δ x) t) ∧
    (∫ x, ∫ t, weighted u x (δ x) t) = ∫ t, cost δ t * u t ^ 2 := by
  let f := fun p : V d × V d => weighted u p.2 (δ p.2) p.1
  have hm : Measurable f := by
    have := h.1
    have cu := hu.continuous
    unfold f weighted
    exact pdf_cont.measurable.mul (by fun_prop)
  have hf : Integrable f (volume.prod volume) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨.of_forall fun t => ?_, ?_⟩
    · apply (finite_iff t _).mp
      exact (h.2.1 t).const_mul (u t ^ 2)
    · apply (int_loss h hu hc).congr
      filter_upwards with t
      rw [← int_x]
      exact integral_congr_ae (.of_forall fun x => (Real.norm_of_nonneg
        (mul_nonneg (pdf_pos t x).le (mul_nonneg (sq_nonneg _) (sq_nonneg _)))).symm)
  refine ⟨hf.integral_prod_right, ?_⟩
  rw [← integral_prod_symm f hf, integral_prod f hf]
  exact integral_congr_ae (.of_forall (int_x u δ))

lemma fubini_price (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u) :
    Integrable (fun x => ∫ t, price u x t) ∧
    (∫ x, ∫ t, price u x t) = 4 * energy u := by
  let f := fun p : V d × V d => price u p.2 p.1
  have hm : Measurable f :=
    pdf_cont.measurable.mul ((price_cont hu).comp continuous_fst).measurable
  have eq (t : V d) : (∫ x, f (t,x)) = 4 * ‖fderiv ℝ u t‖ ^ 2 := by
    unfold f price
    rw [← expectation t (fun _ => 4 * ‖fderiv ℝ u t‖ ^ 2), integral_const]
    simp
  have hf : Integrable f (volume.prod volume) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨.of_forall fun t => ?_, ?_⟩
    · exact (finite_iff t (fun _ => 4 * ‖fderiv ℝ u t‖ ^ 2)).mp (integrable_const _)
    · apply ((price_cont hu).integrable_of_hasCompactSupport (price_support hc)).congr
      filter_upwards with t
      rw [← eq]
      exact integral_congr_ae (.of_forall fun x => (Real.norm_of_nonneg
        (mul_nonneg (pdf_pos t x).le (by positivity : 0 ≤ 4 * ‖fderiv ℝ u t‖ ^ 2))).symm)
  refine ⟨hf.integral_prod_right, ?_⟩
  rw [← integral_prod_symm f hf, integral_prod f hf, energy, ← integral_const_mul]
  simp_rw [eq, grad_norm]

theorem gain_bound (h : Safe δ) (u : V d → ℝ) (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u) :
    Integrable (fun t => gain δ t * u t ^ 2) ∧
    (∫ t, gain δ t * u t ^ 2) ≤ 4 * energy u := by
  obtain ⟨ha, he⟩ := fubini safe_id hu hc
  obtain ⟨hb, hf⟩ := fubini h hu hc
  obtain ⟨hp, hg⟩ := fubini_price hu hc
  have hn := integral_mono ha (hb.add hp) (fun x => fixed hu hc x (δ x))
  rw [he, integral_add' hb hp, hf, hg] at hn
  have hi := int_loss safe_id hu hc
  have hj := int_loss h hu hc
  simp_rw [risk_id] at hn hi
  simp only [gain, sub_mul]
  exact ⟨hi.sub hj, by rw [integral_sub hi hj]; linarith⟩

end Arche.Lessons.Astra.ClaimsDevProbStatisticsTwoMeansFlatHills2.Average
