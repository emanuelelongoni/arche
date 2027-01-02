import Arche.Lessons.Astra.AnaPotentialHeatAndGrids1.Kernel
import Arche.Lessons.Astra.AnaPotentialHeatAndGrids1.Variation
import Arche.Lessons.Distributions.Radial

namespace Arche.Lessons.Astra.AnaPotentialHeatAndGrids1.TestDisc
noncomputable section

open Set Metric MeasureTheory Filter
open Arche.Lessons.Potential
open Arche.Lessons.Potential.Energy hiding ker
open Arche.Lessons.Potential.Capacity
open scoped Classical Topology ENNReal
open Arche.Lessons.Astra.AnaPotentialHeatAndGrids1.Shared
open Arche.Lessons.Pde.MeanValue
open Arche.Lessons.Potential.Subharmonic
variable {K A U : Set X} {μ ν : Measure ℂ} {M N r R : ℝ} {a x : X}

open Arche.Lessons.Astra.AnaPotentialHeatAndGrids1 Arche.Lessons.Astra.AnaPotentialHeatAndGrids1.Kernel
open Arche.Lessons.Distributions

def uniform (x : X) (r : ℝ) : Measure ℂ := (nb x r).map C

lemma unif_prob (x : X) (hr : 0 < r) : IsProbabilityMeasure (uniform x r) := by
  have := nbProb x hr
  constructor
  rw [uniform,Measure.map_apply C.continuous.measurable MeasurableSet.univ,preimage_univ,measure_univ]

lemma unif_on (hK : IsCompact K) (s : closedBall x r ⊆ K) : OnSet (car K) (uniform x r) := by
  rw [OnSet,uniform,Measure.map_apply C.continuous.measurable (car_comp hK).measurableSet.compl]
  refine measure_mono_null (t := (closedBall x r)ᶜ) ?_ (ae_iff.mp (ae_closed x r))
  exact fun z hz h => hz (mem_image_of_mem C (s h))

lemma mix_unif [IsFiniteMeasure μ] (hK : IsCompact K) (hμ : OnSet (car K) μ)
    (hr : 0 < r) (s : closedBall x r ⊆ K) (M : ℝ) :
    mix M (uniform x r) μ ≤ pot M μ x := by
  have := unif_prob x hr
  have c := (pot_cont hK hμ M).comp C.symm.continuous
  rw [mix_eq hK (unif_on hK s) hμ,uniform,integral_map C.continuous.measurable.aemeasurable
    (by simpa only [Function.comp_def] using c.aestronglyMeasurable)]
  simpa only [LinearIsometryEquiv.symm_apply_apply] using mean_pot hK hμ M hr x

lemma log_int (x : X) (hr : 0 < r) : Integrable (fun y => -Real.log ‖y-x‖) (nb x r) := by
  have i : IntegrableOn (fun y : X => Real.log ‖y‖) (ball 0 r) := by
    refine Radial.integrableOn_ball (n := 2) (K := Real.log) ?_
    simpa using (Real.continuous_mul_log.continuousOn.integrableOn_compact
      (isCompact_Icc (a := 0) (b := r))).mono_set Ioo_subset_Icc_self
  have j := ((measurePreserving_sub_right volume x).restrict_preimage measurableSet_ball).integrable_comp_of_integrable i.integrable
  apply nbIntegrable hr
  apply Integrable.neg
  exact j.mono_measure (Measure.restrict_mono (by intro y hy; simpa [dist_eq_norm] using hy) le_rfl)

lemma unif_finite (hK : IsCompact K) (hr : 0 < r) (s : closedBall x r ⊆ K) :
    ∃ b : ℝ, I (uniform x r) (uniform x r) ≤ b := by
  have := unif_prob x hr
  have hm := unif_on hK s
  obtain ⟨R,pR,hR⟩ := radius (car_comp hK)
  refine ⟨∫ y, -Real.log ‖y-x‖ ∂nb x r,leOf hm pR hR (fun m => ?_)⟩
  let M := (m:ℝ) - Real.log R
  apply EReal.coe_le_coe_iff.mpr
  apply (mix_unif hK hm hr s M).trans
  have hi := int_tr hK hm M x
  rw [pot,uniform,integral_map C.continuous.measurable.aemeasurable hi.aestronglyMeasurable]
  have hnb := nbProb x hr
  have h : ∀ᵐ y ∂nb x r, y ≠ x := ae_nb (ae_restrict_of_ae (Measure.ae_ne _ _))
  apply integral_mono_ae ((integrable_map_measure hi.aestronglyMeasurable
      C.continuous.measurable.aemeasurable).mp hi) (log_int x hr)
  filter_upwards [h] with y hy
  rw [Function.comp_apply,tr_eq,C.symm_apply_apply,dist_comm,dist_eq_norm,neg_le_neg_iff]
  exact Real.log_le_log (norm_pos_iff.mpr (sub_ne_zero.mpr hy)) (le_max_left _ _)

/-- Test the equilibrium condition on a small disc, then use the
upper bound by the mean at the centre, for the same truncation. -/
theorem point [IsProbabilityMeasure μ] (hK : IsCompact K) (hμ : OnSet (car K) μ)
    {v c : ℝ} (hv : V (car K) = v) (e : I μ μ = v) (hc : c < v)
    (hx : x ∈ interior K) : ∃ M, c < pot M μ x := by
  obtain ⟨r,hr,s⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  have := unif_prob x hr
  obtain ⟨b,hb⟩ := unif_finite hK hr s
  obtain ⟨M,hM⟩ := Variation.variation (car_comp hK) hμ (unif_on hK s) hv e hb hc
  exact ⟨M,hM.trans_le (mix_unif hK hμ hr s M)⟩

theorem all_at_once [IsProbabilityMeasure μ] (hK : IsCompact K) (hμ : OnSet (car K) μ)
    {v c : ℝ} (hv : V (car K) = v) (e : I μ μ = v) (hc : c < v)
    (hA : IsCompact A) (s : A ⊆ interior K) : ∃ M, ∀ x ∈ A, c < pot M μ x := by
  refine hA.elim_directed_cover (fun M => {x | c < pot M μ x})
    (fun M => isOpen_lt continuous_const (pot_cont hK hμ M)) ?_ ?_
  · intro x hx
    exact mem_iUnion.mpr (point hK hμ hv e hc (s hx))
  · intro i j
    exact ⟨max i j,fun x hx => lt_of_lt_of_le hx (pot_mono hK hμ (le_max_left _ _) x),
      fun x hx => lt_of_lt_of_le hx (pot_mono hK hμ (le_max_right _ _) x)⟩

end
end Arche.Lessons.Astra.AnaPotentialHeatAndGrids1.TestDisc
