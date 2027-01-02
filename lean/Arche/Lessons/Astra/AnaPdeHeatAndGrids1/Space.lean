import Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Linear

namespace Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Space
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real
open Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Shared
open scoped ContDiff RealInnerProductSpace
set_option maxHeartbeats 800000
open Arche.Lessons.Astra.AnaPdeHeatAndGrids1 Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Regular


variable {n : ℕ} {u v : Field n} {h : E n → ℝ} {c t r : ℝ} {x : E n}

theorem sliceT (s : Smooth u) (x : E n) : Sm (u x) :=
  s.comp (contDiff_const.prodMk contDiff_id)

theorem sliceX (s : Smooth u) (r : ℝ) : ContDiff ℝ ∞ (fun x => u x r) :=
  s.comp (contDiff_id.prodMk contDiff_const)

theorem wholeX (s : Smooth u) (i : Fin n) :
    uncurry (dx i u) = fun z => fderiv ℝ (uncurry u) z (b n i,0) := by
  funext z
  exact congrArg (fun L : E n →L[ℝ] ℝ => L (b n i))
    (((s.differentiable (by simp) z).hasFDerivAt.comp z.1
      (hasFDerivAt_prodMk_left z.1 z.2)).fderiv)

theorem wholeT (s : Smooth u) :
    uncurry (dt u) = fun z => fderiv ℝ (uncurry u) z (0,1) := by
  funext z
  exact ((s.differentiable (by simp) z).hasFDerivAt.comp z.2
    (hasFDerivAt_prodMk_right z.1 z.2)).hasDerivAt.deriv

theorem smX (i) (s : Smooth u) : Smooth (dx i u) := by
  unfold Smooth;rw [wholeX s]
  exact (s.fderiv_right (by simp : ∞+1 ≤ (∞:ℕ∞ω))).clm_apply contDiff_const

theorem smT (s : Smooth u) : Smooth (dt u) := by
  unfold Smooth;rw [wholeT s]
  exact (s.fderiv_right (by simp : ∞+1 ≤ (∞:ℕ∞ω))).clm_apply contDiff_const

theorem partial_eval (s : Smooth u) (z v w : E n × ℝ) :
    fderiv ℝ (fun y => fderiv ℝ (uncurry u) y w) z v =
      fderiv ℝ (fderiv ℝ (uncurry u)) z v w := by
  have sm := s.fderiv_right (by simp : ∞+1 ≤ (∞:ℕ∞ω))
  rw [fderiv_clm_apply (sm.differentiable (by simp) z) (differentiableAt_const _)]
  simp

theorem mixed (s : Smooth u) (i : Fin n) : dt (dx i u) = dx i (dt u) := by
  have h : uncurry (dt (dx i u)) = uncurry (dx i (dt u)) := by
    rw [wholeT (smX i s),wholeX (smT s),wholeX s i,wholeT s]
    funext z
    rw [partial_eval s,partial_eval s]
    exact (s.contDiffAt (x := z)).isSymmSndFDerivAt (by simp) _ _
  exact funext fun x => funext fun t => congrFun h (x,t)

theorem dtAdd (h : Smooth u) (g : Smooth v) :
    dt (fun x t => u x t + v x t) = fun x t => dt u x t + dt v x t :=
  funext fun x => Linear.ddAdd (sliceT h x) (sliceT g x)

theorem dxAdd (i) (h : Smooth u) (g : Smooth v) :
    dx i (fun x t => u x t + v x t) = fun x t => dx i u x t + dx i v x t := by
  funext x t
  exact congrArg (fun L : E n →L[ℝ] ℝ => L (b n i))
    ((((sliceX h t).differentiable (by simp) x).hasFDerivAt.add
      ((sliceX g t).differentiable (by simp) x).hasFDerivAt).fderiv)

theorem dxScale (i) (s : Smooth u) (c : ℝ) :
    dx i (fun x t => c*u x t) = fun x t => c * dx i u x t := by
  funext x t
  exact congrArg (fun L : E n →L[ℝ] ℝ => L (b n i))
    ((((sliceX s t).differentiable (by simp) x).hasFDerivAt.const_smul c).fderiv)
end
end Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Space

