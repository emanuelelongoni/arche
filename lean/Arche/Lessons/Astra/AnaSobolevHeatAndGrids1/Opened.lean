import Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.Corner
import Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.Conformal

/-! Step 2. Harmonicity on the open half-disc, with finite Dirichlet integral. -/

noncomputable section
namespace Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.Opened

open Set Metric Filter Topology
open _root_.MeasureTheory Arche.Lessons.SobolevSpaces.Basic
open Arche.Lessons.SobolevSpaces.Dirichlet Shared ClassicalSolution Frames Sides Sector Corner Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.Conformal
open scoped Classical ContDiff Gradient RealInnerProductSpace ENNReal
set_option maxHeartbeats 650000
open InnerProductSpace


variable {U : Set Plane} {P : Polygon U} {F u : Scalar} {v : Plane}
variable (q : Chart P F v)

lemma w_harm (h : ClassicalData U F u) {z : ℂ} (hz : z ∈ half (q.R ^ q.α)) :
    HarmonicAt (q.w u) z :=
  harmonic_comp (q.local_harm h (back q.angle q.radius hz))
    (pow_analytic (half_slit (show z ∈ halfCl (q.R ^ q.α) from ⟨hz.1,hz.2.le⟩)) _)

lemma sector_energy (h : ClassicalData U F u) :
    IntegrableOn (fun z => ‖∇ (q.localU u) z‖ ^ 2) (wedge q.α q.R) := by
  have E : IntegrableOn (fun x => ‖∇ (U.indicator u) x‖ ^ 2) U := by
    have e : IntegrableOn (fun x => ‖∇ u x‖ ^ 2) U :=
      h.zero.grad_mem.integrable_norm_pow (p := 2) (by decide)
    apply e.congr
    filter_upwards [ae_restrict_mem P.isOpen.measurableSet] with x hx
    rw [(Cutoff.indicator_inside P.isOpen u hx).gradient_eq]
  have iso : Isometry (frame v q.e) := Isometry.of_dist_eq (frame_dist v q.e)
  have i := ((frame_measure v q.e).integrableOn_comp_preimage
    iso.isClosedEmbedding.measurableEmbedding).mpr E
  have s : wedge q.α q.R ⊆ frame v q.e ⁻¹' U := fun _ hz => q.within_sector hz
  apply (i.mono_set s).congr
  exact .of_forall fun x => congrArg (fun y : ℝ => y ^ 2)
    (norm_grad_frame (U.indicator u) v q.e x).symm

lemma power_image : power q.α⁻¹ '' half (q.R ^ q.α) = wedge q.α q.R := by
  refine Subset.antisymm (image_subset_iff.mpr fun _ h => back q.angle q.radius h) ?_
  exact fun z hz => ⟨power q.α z, widen q.angle hz, before q.angle hz.1⟩

theorem finite_energy (h : ClassicalData U F u) :
    IntegrableOn (fun z => ‖γ (q.w u) z‖ ^ 2) (half (q.R ^ q.α)) ∧
    (∫ z in half (q.R ^ q.α), ‖γ (q.w u) z‖ ^ 2) =
      ∫ z in wedge q.α q.R, ‖∇ (q.localU u) z‖ ^ 2 := by
  rw [← power_image q]
  apply energy_change (half_open _).measurableSet (back_inj q.angle _)
  · exact fun z hz => (pow_deriv (half_slit (show z ∈ halfCl (q.R ^ q.α) from
      ⟨hz.1,hz.2.le⟩)) _).differentiableAt
  · exact fun _ hz => (q.local_harm h (back q.angle q.radius hz)).1.differentiableAt two_ne_zero
  · rw [power_image]
    exact sector_energy q h

end Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.Opened
