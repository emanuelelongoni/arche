import Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Push

namespace Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Early
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real
open Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Shared
open scoped ContDiff RealInnerProductSpace
set_option maxHeartbeats 800000
open Arche.Lessons.Astra.AnaPdeHeatAndGrids1 Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Regular
open Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Space Arche.Lessons.Astra.AnaPdeHeatAndGrids1.CompactInt
open Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Surface Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Flux
open Arche.Lessons.Astra.AnaPdeHeatAndGrids1.SpaceOp Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Darboux Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Linear Arche.Lessons.Astra.AnaPdeHeatAndGrids1.TestPowers
open Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Kernel
open Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Tail Arche.Lessons.Astra.AnaPdeHeatAndGrids1.RawDerivative
open Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Late Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Parity Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Off
open Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Quiet Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Moments
open Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Push


variable {n k j : ℕ} {a c B r s t z : ℝ} {m l : ℝ → ℝ}
variable {x : E n} {R t₁ t₂ : ℝ} {f g : E n → ℝ}

theorem early (hn : 2 ≤ n) (e : ¬Odd n) (hc : 0 < c)
    (v : ContDiff ℝ ∞ g) (p : Supported R g) (ht : 0 < t) (h : c*t + R < ‖x‖) :
    wave c (fun _ => 0) g x t = 0 := by
  let z : E n → ℝ := fun _ => 0
  have ec : G n (mean g x) =ᶠ[𝓝 (c*t)] G n (mean z x) := by
    filter_upwards [Ioo_mem_nhds (mul_pos hc ht) (show c*t < ‖x‖-R by linarith)] with r hr
    simp only [G,ite_eq_right e]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hr.1.le] at hs
    have zero (θ : S n) : g (x+s • θ.val) = 0 := by
      have l := norm_sub_le (x+s • θ.val) (s • θ.val)
      rw [add_sub_cancel_right,norm_smul,mem_sphere_zero_iff_norm.mp θ.property,
        mul_one,Real.norm_eq_abs,abs_of_nonneg hs.1] at l
      exact p _ (by linarith [hs.2,hr.2])
    simp [mean,z,zero]
  rw [push,formulaW hn hc v x ht,formula,(lower_congr _ ec).eq_of_nhds]
  change formula c z x t = _
  rw [← formulaW hn hc (show ContDiff ℝ ∞ z from contDiff_const) x ht,Wzero]

/-- A nonzero push supported in the unit ball. An observer at distance
three hears nothing for 0 < ct < 1 and hears the wave for every ct > 4. -/
theorem gap [NeZero n] (hn : 2 ≤ n) (e : ¬Odd n) (hc : 0 < c) :
    ∃ (g : E n → ℝ) (x : E n), ContDiff ℝ ∞ g ∧ Supported 1 g ∧ ‖x‖ = 3 ∧
      (∀ t, 0 < t → c*t < 1 → wave c (fun _ => 0) g x t = 0) ∧
      (∀ t, 4 < c*t → wave c (fun _ => 0) g x t ≠ 0) := by
  let g (y : E n) := expNegInvGlue (1-‖y‖^2)
  have v : ContDiff ℝ ∞ g := expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))
  have p : Supported 1 g := fun y hy => expNegInvGlue.zero_of_nonpos (by nlinarith)
  have pos : ∀ y, 0 ≤ g y := fun _ => expNegInvGlue.nonneg _
  have nz : g ≠ fun _ => 0 := by
    intro q
    exact (show 0 < g 0 from expNegInvGlue.pos_of_pos (by simp)).ne' (congrFun q 0)
  let x := (3:ℝ) • b n 0
  have hx : ‖x‖ = 3 := by rw [norm_smul,(b n).norm_eq_one];norm_num
  refine ⟨g,x,v,p,hx,fun t ht h => early hn e hc v p ht (by linarith),?_⟩
  intro t ht
  exact right_ne_zero_of_mul (Push.sign hn e hc v p pos nz x (by linarith : ‖x‖+1 < c*t)).ne'

theorem antisymmetric [NeZero n] (c : ℝ) (v : ContDiff ℝ ∞ g) (h : ∀ y, g (-y) = -g y)
    (t : ℝ) : wave c (fun _ => 0) g 0 t = 0 := by
  have z (r : ℝ) : mean g 0 r = 0 := by
    have a := Surface.even v.continuous 0 r
    have b : mean g 0 (-r) = -mean g 0 r := by
      simp only [mean,zero_add,neg_smul,h,integral_neg,neg_div]
    linarith
  rw [push,Wnull g 0 c z]

/-- Specializing the cited one-dimensional formula after both
travelling endpoints have passed the support. -/
theorem line (f g : ℝ → ℝ) (p : ∀ s, R < |s| → f s = 0)
    (q : ∀ s, R < |s| → g s = 0) (x : ℝ) (ht : 0 ≤ t) (hc : 0 < c)
    (lt : |x|+R < c*t) :
    (f (x+c*t)+f (x-c*t))/2 + 1/(2*c) * (∫ s in x-c*t..x+c*t, g s) =
      1/(2*c) * ∫ s, g s := by
  have a : R < x+c*t := by linarith [neg_le_abs x]
  have b : x-c*t < -R := by linarith [le_abs_self x]
  rw [p _ (a.trans_le (le_abs_self _)),p _ (by linarith [neg_le_abs (x-c*t)]),
    zero_add,zero_div,zero_add,intervalIntegral.integral_of_le (by linarith [mul_nonneg hc.le ht])]
  congr 1
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro s hs
  apply q s
  by_contra! h
  exact hs ⟨by linarith [neg_le_abs s],by linarith [le_abs_self s]⟩
end
end Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Early

