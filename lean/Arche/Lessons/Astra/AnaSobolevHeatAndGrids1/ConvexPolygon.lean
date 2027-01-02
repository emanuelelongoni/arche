import Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.SmoothLoad
import Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.Approximation
import Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.Higher

/-! The convex polygon identity. The equations and all Sobolev hypotheses use the lesson definitions. -/

noncomputable section
namespace Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.ConvexPolygon

open Set Metric Filter Topology
open _root_.MeasureTheory Arche.Lessons.SobolevSpaces.Basic
open Arche.Lessons.SobolevSpaces.Dirichlet Shared
open scoped Classical ContDiff Gradient RealInnerProductSpace ENNReal
set_option maxHeartbeats 650000


/-- **ana.sobolev.convex-polygon.proof.** For the real Dirichlet problem
on the interior of a convex polygon all second weak derivatives are in L².
The full Hessian and the given load have the same L² norm. -/
theorem convex_polygon {U : Set Plane} (P : Polygon U) {F u : Scalar} {g : Vector}
    (load : MemLp F 2 (volume.restrict U))
    (solution : HasGrad0 U 2 u g) (eqn : WeakEq U F g) :
    Multipliers.Weak.H 2 U u ∧
    ∃ a b c : Scalar,
      MemLp a 2 (volume.restrict U) ∧ MemLp b 2 (volume.restrict U) ∧
      MemLp c 2 (volume.restrict U) ∧
      WeakDeriv U 0 (fun x => g x 0) a ∧ WeakDeriv U 1 (fun x => g x 0) b ∧
      WeakDeriv U 0 (fun x => g x 1) b ∧ WeakDeriv U 1 (fun x => g x 1) c ∧
      (∫ x in U, a x ^ 2 + 2 * b x ^ 2 + c x ^ 2) = ∫ x in U, F x ^ 2 := by
  have smooth := SmoothLoad.smooth_load P
  have r := Approximation.all_loads P.bounded P.isOpen smooth load solution eqn
  exact ⟨Higher.higher solution r,r⟩

end Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.ConvexPolygon
