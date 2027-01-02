import Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Push

namespace Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Limit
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

theorem power (hn : 2 ≤ n) (e : ¬ Odd n) : 2 * N n + 1 = n-1 := by
  have u := ((dim_cases hn).resolve_left (fun g => e g.2)).1
  omega

theorem leading (hn : 2 ≤ n) (e : ¬ Odd n) (hc : 0 < c) (hb : 0 < B) (cut : ‖x‖+R ≤ B)
    (v : ContDiff ℝ ∞ g) (p : Supported R g) :
    Tendsto (fun t => t^(n-1) * wave c (fun _ => 0) g x t) atTop
      (𝓝 (coeff c n * (c⁻¹)^(n-1) * ∫ s in Icc (0:ℝ) B, wt g x s)) := by
  have u : Tendsto (fun t => c*t) atTop atTop := tendsto_id.const_mul_atTop hc
  have z : Tendsto (fun t => ((c*t)⁻¹)^2) atTop (𝓝 0) := by
    simpa using u.inv_tendsto_atTop.pow 2
  have a := (Series.analytic hb (wtC v x) (N n) (z := 0)
    (by rw [abs_zero];positivity)).continuousAt.tendsto.comp z
  have init : profile B (N n) (wt g x) 0 = ∫ s in Icc (0:ℝ) B, wt g x s := by simp [profile]
  rw [← init]
  refine (a.const_mul (coeff c n * (c⁻¹)^(n-1))).congr' ?_
  filter_upwards [u.eventually (eventually_gt_atTop B),eventually_gt_atTop 0]
    with t (hr : B < c*t) (ht : 0 < t)
  rw [push,lateW hn e hc hb cut v p hr,scale_raw _ _ hb hr,power hn e]
  have b : t^(n-1) * ((c*t)⁻¹)^(n-1) = (c⁻¹)^(n-1) := by
    rw [← mul_pow,show t * (c*t)⁻¹ = c⁻¹ by field_simp]
  simp only [comp_apply,wt]
  rw [← b];ring

/-- Part (d). -/
theorem late_push [NeZero n] (hn : 2 ≤ n) (e : ¬Odd n) (hc : 0 < c)
    (v : ContDiff ℝ ∞ g) (p : Supported R g) (h : ∀ y, 0 ≤ g y)
    (nz : g ≠ fun _ => 0) (x : E n) :
    (∀ t, ‖x‖+R < c*t → 0 < (-1:ℝ)^N n * wave c (fun _ => 0) g x t) ∧
    ∃ a : ℝ, a ≠ 0 ∧ Tendsto (fun t => t^(n-1) * wave c (fun _ => 0) g x t) atTop (𝓝 a) := by
  refine ⟨fun _ => Push.sign hn e hc v p h nz x,?_⟩
  let B := ‖x‖+R+1
  have cut : ‖x‖+R < B := by unfold B;linarith
  have r : 0 < R := lt_of_not_ge (fun a => nz (nonzero_radius v.continuous p a))
  have bp := (add_pos_of_nonneg_of_pos (norm_nonneg _) r).trans cut
  exact ⟨_,mul_ne_zero (mul_ne_zero (coeff_ne hc n) (pow_ne_zero _ (inv_ne_zero hc.ne')))
    (mass v p h nz cut).ne',leading hn e hc bp cut.le v p⟩
end
end Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Limit

