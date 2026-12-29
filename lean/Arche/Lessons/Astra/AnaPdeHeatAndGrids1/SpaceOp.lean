import Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Surface
import Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Flux

namespace Arche.Lessons.Astra.AnaPdeHeatAndGrids1.SpaceOp
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real
open Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Shared
open scoped ContDiff RealInnerProductSpace
set_option maxHeartbeats 800000
open Arche.Lessons.Astra.AnaPdeHeatAndGrids1 Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Regular
open Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Space Arche.Lessons.Astra.AnaPdeHeatAndGrids1.CompactInt
open Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Surface Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Flux


variable {n : ℕ} {u v : Field n} {h : E n → ℝ} {c t r : ℝ} {x : E n}

theorem dxMean (s : ContDiff ℝ ∞ h) (i : Fin n) : dx i (mean h) = mean (D i h) := by
  let U : Field n := fun x r => ∫ y in S n, h (x+r • y) ∂surfaceMeasure n
  have sm : Smooth U := by
    apply ContDiff.parametric_integral (isCompact_sphere _ _) Subset.rfl (measure_ne_top _ _)
    exact s.comp (contDiff_fst.fst.add (contDiff_fst.snd.smul contDiff_snd))
  rw [ambient,ambient (D i h),dxScale i sm]
  funext x r
  let F (z y : E n) := h (z+r • y)
  have f : ContDiff ℝ ∞ (uncurry F) := by
    unfold F Function.uncurry;fun_prop
  unfold dx U
  rw [under (isCompact_sphere _ _) (measure_ne_top _ _) f]
  congr 1
  apply setIntegral_congr_fun isClosed_sphere.measurableSet
  intro y _
  exact congrArg (fun L : E n →L[ℝ] ℝ => L (b n i))
    (((s.differentiable (by simp) _).hasFDerivAt.comp x
      ((hasFDerivAt_id x).add_const (r • y))).fderiv)

variable {w φ : ℝ → ℝ} {a : ℝ}
theorem mixField (a : ℝ) (hw : Sm w) (hp : Sm φ) (s : Smooth u) :
    Smooth (fun x => mix a w φ (u x)) := by
  apply ContDiff.parametric_integral isCompact_Icc Subset.rfl measure_Icc_lt_top.ne
  exact (hw.comp contDiff_snd).mul (s.comp (contDiff_fst.fst.prodMk
    (contDiff_fst.snd.mul (hp.comp contDiff_snd))))

theorem dxMix (a : ℝ) (hw : Sm w) (hp : Sm φ) (s : Smooth u) (i : Fin n) :
    dx i (fun x => mix a w φ (u x)) = fun x => mix a w φ (dx i u x) := by
  funext x r
  let F (z : E n) (y : ℝ) := w y * u z (r * φ y)
  have f : ContDiff ℝ ∞ (uncurry F) :=
    (hw.comp contDiff_snd).mul (s.comp (contDiff_fst.prodMk
      (contDiff_const.mul (hp.comp contDiff_snd))))
  unfold dx mix
  rw [under isCompact_Icc measure_Icc_lt_top.ne f]
  apply setIntegral_congr_fun measurableSet_Icc
  intro y _
  exact congrArg (fun L : E n →L[ℝ] ℝ => L (b n i))
    ((((sliceX s (r*φ y)).differentiable (by simp) x).hasFDerivAt.const_smul (w y)).fderiv)

theorem baseField (s : Smooth u) :
    Smooth (fun x => base n (u x)) := by
  by_cases a : Odd n
  · simpa only [base,a,ite_true] using s
  · simp only [base,ite_eq_right a]
    exact mixField _ (by unfold Sm;fun_prop) (by unfold Sm;fun_prop) s

theorem dxBase (s : Smooth u) (i) :
    dx i (fun x => base n (u x)) = fun x => base n (dx i u x) := by
  by_cases a : Odd n
  · simp only [base,a,ite_true]
  · simp only [base,ite_eq_right a]
    exact dxMix _ (by unfold Sm;fun_prop) (by unfold Sm;fun_prop) s i

theorem raiseField (k) (s : Smooth u) : Smooth (fun x => raise k (u x)) :=
  (contDiff_const.mul s).add (contDiff_snd.mul (smT s))

theorem dxTimeFactor (s : Smooth u) (i : Fin n) :
    dx i (fun x r => r * u x r) = fun x r => r * dx i u x r := by
  funext x r
  exact congrFun (congrFun (dxScale i s r) x) r

theorem dxRaise (k) (s : Smooth u) (i : Fin n) :
    dx i (fun x => raise k (u x)) = fun x => raise k (dx i u x) := by
  let c := 2*(k:ℝ)+3
  have a : Smooth (fun x r => c*u x r) := contDiff_const.mul s
  have d : Smooth (fun x r => r*dt u x r) := contDiff_snd.mul (smT s)
  change dx i (fun x r => c*u x r + r*dt u x r) = _
  rw [dxAdd i a d,dxScale i s,dxTimeFactor (smT s),← mixed s]
  rfl

theorem coreField (k : ℕ) (s : Smooth u) : Smooth (fun x => core k (u x)) := by
  induction k generalizing u with
  | zero => exact contDiff_snd.mul s
  | succ k ih => exact ih (raiseField k s)

theorem dxCore (k : ℕ) (s : Smooth u) (i : Fin n) :
    dx i (fun x => core k (u x)) = fun x => core k (dx i u x) := by
  induction k generalizing u with
  | zero => exact dxTimeFactor s i
  | succ k ih =>
    change dx i (fun x => core k (raise k (u x))) = _
    rw [ih (raiseField k s),dxRaise k s]
    rfl

theorem smLF (s : Smooth u) : Smooth (fun x => L n (u x)) :=
  (coreField _ (baseField s)).div_const _

theorem dxL (s : Smooth u) (i : Fin n) :
    dx i (fun x => L n (u x)) = fun x => L n (dx i u x) := by
  unfold L
  simp only [div_eq_inv_mul]
  rw [dxScale _ (coreField _ (baseField s)),dxCore _ (baseField s),dxBase s]
end
end Arche.Lessons.Astra.AnaPdeHeatAndGrids1.SpaceOp

