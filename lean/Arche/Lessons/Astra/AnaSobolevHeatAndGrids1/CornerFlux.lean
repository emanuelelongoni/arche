import Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.Hessian
import Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.Green

/-! The circular boundary terms are controlled by the weighted gradient times the Hessian. -/

noncomputable section
namespace Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.CornerFlux

open Set Metric Filter Topology
open _root_.MeasureTheory Arche.Lessons.SobolevSpaces.Basic
open Arche.Lessons.SobolevSpaces.Dirichlet Shared ClassicalSolution LocalLp Sides CornerEstimates Divergence Divergence.Flow Hessian Green
open scoped Classical ContDiff Gradient RealInnerProductSpace ENNReal
set_option maxHeartbeats 650000


variable {U : Set Plane} {P : Polygon U} {v : Plane} {u : Scalar}

lemma radius_deriv (i : Fin 2) (v x : Plane) :
    |partial' i (radiusSq v) x| ≤ 2 * dist x v := by
  have e : fderiv ℝ (radiusSq v) x = fderiv ℝ (fun y : Plane => ‖y‖ ^ 2) (x - v) :=
    fderiv_comp_sub (f := fun y : Plane => ‖y‖ ^ 2) (𝕜 := ℝ) (x := x) v
  rw [partial', e, fderiv_norm_sq_apply]
  change |2 • ⟪x - v,unit i⟫| ≤ _
  rw [two_smul, ← two_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), dist_eq_norm]
  exact mul_le_mul_of_nonneg_left (by
    simpa [SobolevSpaces.Basic.unit] using abs_real_inner_le_norm (x - v) (unit i)) (by norm_num)

def size (u : Scalar) (x : Plane) : ℝ :=
  (|dy (dy u) x| + |dy (dx u) x|) + (|dx (dx u) x| + |dx (dy u) x|)

lemma size_mem (s : Smooth U u) (b : SideData P u) (a : CornerData P u) :
    MemLp (size u) 2 (volume.restrict U) := by
  have h (i j) : MemLp (fun x => |partial' i (partial' j u) x|) 2 (volume.restrict U) := by
    simpa only [Real.norm_eq_abs] using (hessian_L2 s b a i j).norm
  exact ((h 1 1).add (h 1 0)).add ((h 0 0).add (h 0 1))

lemma size_flux (x v : Plane) :
    |(cofactor u).flux (radiusSq v) x| ≤ (‖∇ u x‖ * size u x) * (2 * dist x v) := by
  have bound (i j : Fin 2) (a b : ℝ) :
      |partial' i u x * a - partial' j u x * b| ≤ ‖∇ u x‖ * (|a| + |b|) := by
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_mul, mul_add]
    exact add_le_add
      (mul_le_mul_of_nonneg_right (SobolevSpaces.Shared.abs_partial_le u i x) (abs_nonneg _))
      (mul_le_mul_of_nonneg_right (SobolevSpaces.Shared.abs_partial_le u j x) (abs_nonneg _))
  rw [flux, size, mul_add, add_mul]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul (bound 0 1 _ _) (radius_deriv 0 v x)
    (abs_nonneg _) (by positivity)) (mul_le_mul (bound 1 0 _ _) (radius_deriv 1 v x)
    (abs_nonneg _) (by positivity))

lemma control (s : Smooth U u) (g : MemLp (∇ u) 2 (volume.restrict U))
    (b : SideData P u) (a : CornerData P u) (hv : v ∈ P.vertices) :
    (cofactor u).Control U (radiusSq v) := by
  refine ⟨fun x => 2 * (weight u v x * size u x),
    (integrable_prod (weighted_L2 s g a hv) (size_mem s b a)).const_mul 2, fun x hx => ?_⟩
  apply (size_flux x v).trans
  change ‖∇ u x‖ * size u x * (2 * dist x v) ≤ |radiusSq v x| * (2 * (weight u v x * size u x))
  rw [radiusSq, ← dist_eq_norm, abs_of_nonneg (sq_nonneg _), LocalLp.weight]
  have p := dist_pos_of_vertex hv hx
  apply le_of_eq
  field_simp

end Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.CornerFlux
