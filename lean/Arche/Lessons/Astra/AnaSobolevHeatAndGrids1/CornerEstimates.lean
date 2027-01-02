import Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.Primitive
import Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.PowerBounds

/-! Step 2. Transfer the holomorphic estimates to the gradient and every real second partial. -/

noncomputable section
namespace Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.CornerEstimates

open Set Metric Filter Topology
open _root_.MeasureTheory Arche.Lessons.SobolevSpaces.Basic
open Arche.Lessons.SobolevSpaces.Dirichlet Shared ClassicalSolution Frames Sides Sector Corner Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.Conformal Primitive
open scoped Classical ContDiff Gradient RealInnerProductSpace ENNReal
set_option maxHeartbeats 650000


variable {U : Set Plane} {F u : Scalar} {v : Plane} {Φ : ℂ → ℂ} {z : ℂ}

/-- The real parts of the two complex derivatives give the directional
derivatives in arbitrary pairs of directions. -/
lemma second_re (a : AnalyticAt ℂ Φ z) (v w : ℂ) :
    fderiv ℝ (fderiv ℝ (fun x => (Φ x).re)) z v w = (deriv (deriv Φ) z * v * w).re := by
  have d : ContDiffAt ℝ 2 (fun y => (Φ y).re) z :=
    Complex.reCLM.contDiff.contDiffAt.comp z
      ((a.contDiffAt : ContDiffAt ℂ 2 Φ z).restrict_scalars ℝ)
  rw [← Frames.second d]
  have e : (fun y => fderiv ℝ (fun x => (Φ x).re) y w) =ᶠ[𝓝 z]
      (fun y => (deriv Φ y * w).re) :=
    a.eventually_analyticAt.mono fun _ h => real_part_diff h.differentiableAt w
  have b := a.deriv.differentiableAt.hasDerivAt.mul_const w
  rw [e.fderiv_eq, real_part_diff b.differentiableAt, b.deriv, mul_right_comm]

lemma grad_estimate (a : AnalyticAt ℂ Φ z) (e : ℂ ≃ₗᵢ[ℝ] Plane)
    (h : u ∘ frame v e =ᶠ[𝓝 z] (fun y => (Φ y).re)) :
    ‖∇ u (frame v e z)‖ = ‖deriv Φ z‖ := by
  rw [← norm_grad_frame, h.gradient_eq, ← norm_gamma]
  have E : γ (fun y => (Φ y).re) z = deriv Φ z := by
    rw [γ, real_part_diff a.differentiableAt, real_part_diff a.differentiableAt, mul_one]
    apply Complex.ext <;> simp
  rw [E]

lemma partial_estimate (a : AnalyticAt ℂ Φ z) (e : ℂ ≃ₗᵢ[ℝ] Plane)
    (h : u ∘ frame v e =ᶠ[𝓝 z] (fun y => (Φ y).re)) (c : ContDiffAt ℝ 2 u (frame v e z))
    (i j : Fin 2) :
    |partial' i (partial' j u) (frame v e z)| ≤ ‖deriv (deriv Φ) z‖ := by
  have b := second_frame v e c (e.symm (unit i)) (e.symm (unit j))
  rw [LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply] at b
  rw [partial_two c, ← b, (h.fderiv (𝕜 := ℝ)).fderiv_eq, second_re a]
  apply (Complex.abs_re_le_norm _).trans
  simp [SobolevSpaces.Basic.unit]

lemma estimate {P : Polygon U} (q : Chart P F v) (h : ClassicalData U F u) (b : SideData P u) :
    ∃ C : ℝ, 0 < C ∧ ∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ ball v ρ, x ∈ U →
      ‖∇ u x‖ ≤ C * dist x v ^ (q.α - 1) ∧
      ∀ i j, |partial' i (partial' j u) x| ≤ C * dist x v ^ (q.α - 2) := by
  obtain ⟨Φ, an, E⟩ := representation q h b
  have t := an 0 (mem_ball_self (Real.rpow_pos_of_pos q.radius _))
  obtain ⟨C,c,d⟩ := PowerBounds.power_estimate t q.angle
  obtain ⟨ρ,p,g⟩ := Metric.eventually_nhds_iff.mp
    (d.and (ball_mem_nhds 0 q.radius))
  refine ⟨C,c,ρ,p,fun x hx m => ?_⟩
  let z := q.e.symm (x - v)
  have f : frame v q.e z = x := by simp [frame,z]
  have n : ‖z‖ = dist x v := by rw [dist_eq_norm]; exact q.e.symm.norm_map _
  have hz : z ∈ ball 0 ρ := mem_ball_zero_iff.mpr (n.trans_lt hx)
  obtain ⟨a,r⟩ := g hz
  have h' : z ∈ sector q.α := (q.mem z r).mp (f.symm ▸ m)
  obtain ⟨s,j,k⟩ := a h'
  have eq := E.eventuallyEq_of_mem (((sector_open q.angle).inter isOpen_ball).mem_nhds
    (show z ∈ wedge q.α q.R from ⟨h',r⟩))
  have s' : ContDiffAt ℝ 2 u (frame v q.e z) := by rw [f]; exact (h.smooth _ m).of_le (by simp)
  have t' := grad_estimate s q.e eq
  have d' (i j : Fin 2) := partial_estimate s q.e eq s' i j
  rw [f] at t'
  rw [← n, t']
  exact ⟨j, fun i l => by simpa only [f] using (d' i l).trans k⟩

def CornerData (P : Polygon U) (u : Scalar) : Prop :=
  ∀ v ∈ P.vertices, ∃ α : ℝ, 1 < α ∧ ∃ C : ℝ, 0 < C ∧ ∃ ρ : ℝ, 0 < ρ ∧
    ∀ x ∈ ball v ρ, x ∈ U →
      ‖∇ u x‖ ≤ C * dist x v ^ (α - 1) ∧
      ∀ i j, |partial' i (partial' j u) x| ≤ C * dist x v ^ (α - 2)

theorem all_corners (P : Polygon U) (t : IsTest U F) (h : ClassicalData U F u)
    (b : SideData P u) : CornerData P u := by
  intro v hv
  obtain ⟨q⟩ := chart_exists t hv
  exact ⟨q.α, q.angle, estimate q h b⟩

end Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.CornerEstimates
