import Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.CornerFlux
import Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.SideFlux
import Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.Interior

/-! Steps 3 and 4. The integral of the determinant vanishes. The load identity follows. -/

noncomputable section
namespace Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.SmoothLoad

open Set Metric Filter Topology
open _root_.MeasureTheory Arche.Lessons.SobolevSpaces.Basic
open Arche.Lessons.SobolevSpaces.Dirichlet Shared ClassicalSolution LocalLp Sides CornerEstimates Divergence Hessian
open scoped Classical ContDiff Gradient RealInnerProductSpace ENNReal
set_option maxHeartbeats 650000


variable {U : Set Plane} {P : Polygon U} {F u : Scalar}

lemma integral_det (h : ClassicalData U F u) (b : SideData P u) (a : CornerData P u) :
    (∫ x in U, detH u x) = 0 := by
  have t := Green.green_formula P (good h.smooth b a) (SideFlux.flat h.smooth b)
    (fun _ m => CornerFlux.control h.smooth h.zero.grad_mem b a m)
  have e : (cofactor u).div =ᵐ[volume.restrict U] (fun x => 2 * detH u x) :=
    (ae_restrict_mem P.isOpen.measurableSet).mono fun _ m => divergence_identity h.smooth m
  rw [integral_congr_ae e, integral_const_mul] at t
  exact (mul_eq_zero.mp t).resolve_left (by norm_num)

/-- The algebraic identity uses both orders of the mixed derivative. -/
lemma smooth_energy (t : IsTest U F) (h : ClassicalData U F u)
    (b : SideData P u) (a : CornerData P u) :
    (∫ x in U, dx (dx u) x ^ 2 + 2 * dx (dy u) x ^ 2 + dy (dy u) x ^ 2) =
      ∫ x in U, F x ^ 2 := by
  have e (x) (hx : x ∈ U) : dx (dx u) x ^ 2 + 2 * dx (dy u) x ^ 2 + dy (dy u) x ^ 2 =
      F x ^ 2 - 2 * detH u x := by
    have q : dx (dx u) x + dy (dy u) x = -F x := by
      simpa only [lap,Fin.sum_univ_two,dx,dy] using h.pde x hx
    rw [detH, ← neg_sq (F x), ← q]
    ring
  have i : IntegrableOn (fun x => F x ^ 2) U := by
    simpa only [sq,IntegrableOn] using integrable_prod (t.memLp (volume.restrict U)) (t.memLp _)
  refine (setIntegral_congr_fun P.isOpen.measurableSet e).trans ?_
  rw [integral_sub i ((det_integrable h.smooth b a).const_mul 2), integral_const_mul,
    integral_det h b a, mul_zero, sub_zero]

theorem smooth_load (P : Polygon U) : SmoothCase U := by
  intro F v g t hv e
  obtain ⟨u,h,k⟩ := Interior.representative P.isOpen t hv e
  have b := straight_sides P t h
  have a := all_corners P t h b
  have m := hessian_L2 h.smooth b a
  have d (i : Fin 2) : partial' i u =ᵐ[volume.restrict U] (fun x => g x i) :=
    k.mono fun x hx => by dsimp only; rw [hx, grad_apply]
  have z : dy (dx u) =ᵐ[volume.restrict U] dx (dy u) :=
    (ae_restrict_mem P.isOpen.measurableSet).mono fun x hx => symmetry (h.smooth x hx) 1 0
  exact ⟨dx (dx u),dx (dy u),dy (dy u), m 0 0, m 0 1, m 1 1,
    weak_congr ((h.smooth.pderiv 0).weak 0) (d 0) .rfl,
    weak_congr ((h.smooth.pderiv 0).weak 1) (d 0) z,
    weak_congr ((h.smooth.pderiv 1).weak 0) (d 1) .rfl,
    weak_congr ((h.smooth.pderiv 1).weak 1) (d 1) .rfl,
    smooth_energy t h b a⟩

end Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.SmoothLoad
