import Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Surface
import Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Flux

namespace Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Darboux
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

theorem multiplied [NeZero n] (s : ContDiff ℝ ∞ h) (x : E n) (hr : 0 < r) :
    r^(n-1)*deriv (mean h x) r =
      ∫ t in (0:ℝ)..r, t^(n-1) * mean (Δ h) x t := by
  have a := flux x hr (F := fun i => D i h) (fun i => (smDir s i).of_le (by simp))
  change (∫ y in ball (0 : E n) r, Δ h (x+y)) = _ at a
  rw [polar (smLap s).continuous x hr] at a
  have e (y : E n) := dot (fderiv ℝ h (x+r • y)) y
  rw [radial s]
  simp_rw [e]
  rw [← mul_div_assoc]
  exact (div_eq_iff (area_pos (n := n)).ne').mpr (a.symm.trans (mul_comm _ _))

theorem multiply_A {m : ℝ → ℝ} (s : Sm m) (ev : ∀ t, m (-t) = m t)
    (hn : 2 ≤ n) (_hr : 0 < r) :
    HasDerivAt (fun t => t^(n-1) * deriv m t) (r^(n-1) * A n m r) r := by
  have d := (hasDerivAt_pow (n-1) r).mul (diff (smD s) r)
  have f := Linear.div_r s r
  rw [Linear.odd_origin s ev,sub_zero] at f
  refine HasDerivAt.congr_deriv d ?_
  unfold A
  rw [← f, Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one]
  rw [show n-1= n-2+1 by omega, Nat.add_sub_cancel,pow_succ r]
  ring

theorem positive [NeZero n] (hn : 2 ≤ n) (s : ContDiff ℝ ∞ h) (x : E n) (hr : 0 < r) :
    A n (mean h x) r = mean (Δ h) x r := by
  have d := multiply_A (sliceT (smMean s) x) (Surface.even s.continuous x) hn hr
  have c := (continuous_id.pow (n-1)).mul (sliceT (smMean (smLap s)) x).continuous
  have f := intervalIntegral.integral_hasDerivAt_right (a := 0)
    (c.intervalIntegrable 0 r) c.stronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt
  have eq : (fun t => t^(n-1)*deriv (mean h x) t) =ᶠ[𝓝 r]
      fun t => ∫ y in (0:ℝ)..t, y^(n-1) * mean (Δ h) x y :=
    Eventually.mono (Ioi_mem_nhds hr) fun _ p => multiplied s x p
  exact mul_left_cancel₀ (pow_ne_zero _ hr.ne') (d.unique (f.congr_of_eventuallyEq eq))

theorem evenA (n : ℕ) {m : ℝ → ℝ} (ev : ∀ t, m (-t) = m t) (r : ℝ) :
    A n m (-r) = A n m r := by
  have d : (fun t => deriv m (-t)) = fun t => -deriv m t := by
    funext t
    have e := deriv_comp_neg m t
    rw [funext ev] at e
    linarith
  have e (t : ℝ) : deriv (deriv m) (-t) = deriv (deriv m) t := by
    have b := deriv_comp_neg (deriv m) t
    rw [d] at b
    erw [deriv.neg (f := deriv m)] at b
    linarith
  simp only [A,mix,neg_mul,e]

theorem darboux [NeZero n] (hn : 2 ≤ n) (s : ContDiff ℝ ∞ h) (x : E n) :
    A n (mean h x) = mean (Δ h) x := by
  have a := (smA n (sliceT (smMean s) x)).continuous
  have b := (sliceT (smMean (smLap s)) x).continuous
  have t : EqOn (A n (mean h x)) (mean (Δ h) x) {0}ᶜ := by
    intro r hr
    rcases lt_or_gt_of_ne (show r ≠ 0 from hr) with e|e
    · rw [← evenA n (Surface.even s.continuous x),positive hn s x (neg_pos.mpr e),
        Surface.even (smLap s).continuous]
    · exact positive hn s x e
  exact funext fun r => t.closure a b (dense_compl_singleton (0:ℝ) r)
end
end Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Darboux

