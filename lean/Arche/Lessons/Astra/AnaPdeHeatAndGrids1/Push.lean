import Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Quiet
import Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Moments

namespace Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Push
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


variable {n k j : ℕ} {a c B r s t z : ℝ} {m l : ℝ → ℝ}
variable {x : E n} {R t₁ t₂ : ℝ} {f g : E n → ℝ}

theorem wt_nonneg [NeZero n] (h : ∀ y, 0 ≤ g y) (x : E n) (hs : 0 ≤ s) :
    0 ≤ wt g x s := by
  apply mul_nonneg (pow_nonneg hs _)
  exact div_nonneg (integral_nonneg (fun _ => h _)) (area_pos (n := n)).le

/-- Polar coordinates give a strictly positive leading moment. -/
theorem mass [NeZero n] (v : ContDiff ℝ ∞ g) (p : Supported R g)
    (h : ∀ y, 0 ≤ g y) (nz : g ≠ fun _ => 0) (cut : ‖x‖+R < B) :
    0 < ∫ s in Icc (0:ℝ) B, wt g x s := by
  have hr : 0 < R := lt_of_not_ge (fun a => nz (nonzero_radius v.continuous p a))
  have hb : 0 < B := (add_pos_of_nonneg_of_pos (norm_nonneg _) hr).trans cut
  let F (y : E n) := g (x+y)
  have f : Continuous F := v.continuous.comp (continuous_const.add continuous_id)
  have i : IntegrableOn F (ball 0 B) :=
    (f.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have pos : 0 ≤ F := fun _ => h _
  have j : 0 < ∫ y in ball 0 B, F y := by
    refine lt_of_le_of_ne (integral_nonneg pos) ?_
    intro z
    have ae := (integral_eq_zero_iff_of_nonneg pos i).mp z.symm
    have e := Measure.eqOn_open_of_ae_eq ae isOpen_ball f.continuousOn continuousOn_const
    apply nz
    funext y
    by_cases q : R < ‖y‖
    · exact p y q
    have b : y-x ∈ ball (0 : E n) B := by
      rw [mem_ball_zero_iff];linarith [norm_sub_le y x]
    simpa [F] using e b
  unfold F at j
  rw [Surface.polar v.continuous x hb,intervalIntegral.integral_of_le hb.le,
    ← integral_Icc_eq_integral_Ioc] at j
  exact pos_of_mul_pos_right j (area_pos (n := n)).le

theorem raw_pos (k : ℕ) (sm : Continuous m) (pos : ∀ s, 0 ≤ s → 0 ≤ m s)
    (nz : 0 < ∫ s in Icc (0:ℝ) B, m s) (hr : B < r) : 0 < raw B k m r := by
  let μ := volume.restrict (Icc (0:ℝ) B)
  have h : ∀ᵐ s ∂μ, 0 ≤ m s * kernel k r s := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs using
      mul_nonneg (pos s hs.1) (ker_pos k hr hs).le
  have i : Integrable (fun s => m s * kernel k r s) μ :=
    (sm.continuousOn.mul ((kerC k).uncurry_left r hr)).integrableOn_compact isCompact_Icc
  refine lt_of_le_of_ne (integral_nonneg_of_ae h) ?_
  intro z
  have ae := (integral_eq_zero_iff_of_nonneg_ae h i).mp z.symm
  have n : m =ᵐ[μ] (fun _ => 0) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,ae] with s hs he
    exact (mul_eq_zero.mp he).resolve_right (ker_pos k hr hs).ne'
  exact nz.ne' ((integral_congr_ae n).trans (integral_zero _ _))

theorem push (c : ℝ) (g : E n → ℝ) (x : E n) (t : ℝ) :
    wave c (fun _ => 0) g x t = W c g x t := by simp [wave,dt,Wzero]

theorem sign [NeZero n] (hn : 2 ≤ n) (e : ¬Odd n) (hc : 0 < c)
    (v : ContDiff ℝ ∞ g) (p : Supported R g) (h : ∀ y, 0 ≤ g y) (nz : g ≠ fun _ => 0)
    (x : E n) (hr : ‖x‖+R < c*t) : 0 < (-1:ℝ)^N n * wave c (fun _ => 0) g x t := by
  obtain ⟨B,hb,lt⟩ := exists_between hr
  have r : 0 < R := lt_of_not_ge (fun a => nz (nonzero_radius v.continuous p a))
  have bp := (add_pos_of_nonneg_of_pos (norm_nonneg _) r).trans hb
  rw [push,lateW hn e hc bp hb.le v p lt,← mul_assoc]
  exact mul_pos (signed hc n) (raw_pos _ (wtC v x) (fun _ => wt_nonneg h x)
    (mass v p h nz hb) lt)
end
end Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Push

