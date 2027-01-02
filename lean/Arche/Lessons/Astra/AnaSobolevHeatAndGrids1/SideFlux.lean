import Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.Tangent
import Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.TestSide

/-! The normal component vanishes linearly along the open sides. -/

noncomputable section
namespace Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.SideFlux

open Set Metric Filter Topology
open _root_.MeasureTheory Arche.Lessons.SobolevSpaces.Basic
open Arche.Lessons.SobolevSpaces.Dirichlet Shared ClassicalSolution Sides Cutoff TestSide LocalLp Divergence Green Hessian Tangent
open scoped Classical ContDiff Gradient RealInnerProductSpace ENNReal
set_option maxHeartbeats 650000


variable {U : Set Plane} {P : Polygon U} {p n x : Plane} {u f : Scalar}

lemma normal_bound (r : ℝ) (hr : 0 < r) (s : Smooth (ball x r) f)
    (hn : ‖n‖ = 1) (h : height p n x = 0)
    (k : ∀ y ∈ ball x r, height p n y = 0 → f y = 0) :
    ∃ M : ℝ, ∀ᶠ y in 𝓝 x, |f y| ≤ |height p n y| * M := by
  let M := ‖fderiv ℝ f x‖ + 1
  have t := ((s x (mem_ball_self hr)).fderiv_right (m := 1) (by simp)).continuousAt.norm
  have b : ∀ᶠ y in 𝓝 x, ‖fderiv ℝ f y‖ < M :=
    t.eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨ρ,q,a⟩ := Metric.eventually_nhds_iff.mp
    (b.and (ball_mem_nhds x hr))
  have c : Continuous (foot p n) := continuous_id.sub ((height_cont p n).smul continuous_const)
  have e : foot p n x = x := by simp [foot,h]
  have z : Tendsto (foot p n) (𝓝 x) (𝓝 x) := by
    simpa only [e] using (c.tendsto x)
  refine ⟨M, ?_⟩
  filter_upwards [ball_mem_nhds x q,z.eventually (ball_mem_nhds x q)] with y hy m
  have l := (convex_ball x ρ).norm_image_sub_le_of_norm_fderiv_le
    (fun w hw => (s w (a hw).2).differentiableAt (by simp)) (fun w hw => (a hw).1.le) m hy
  rw [k _ (a m).2 (on_line hn p y), sub_zero, Real.norm_eq_abs, foot_dist hn, mul_comm M] at l
  exact l

lemma strictly_inside {r : ℝ} (hr : 0 < r) (s : Smooth (ball x r) f) (h : 0 < height p n x) :
    ∃ M : ℝ, ∀ᶠ y in 𝓝 x, |f y| ≤ |height p n y| * M := by
  let M := |f x| / |height p n x| + 1
  have c := (s x (mem_ball_self hr)).continuousAt.abs.div
    (height_cont p n).continuousAt.abs (abs_pos.mpr h.ne').ne'
  have b : ∀ᶠ y in 𝓝 x, |f y| / |height p n y| < M :=
    c.eventually (gt_mem_nhds (lt_add_one _))
  refine ⟨M, ?_⟩
  filter_upwards [b,(height_cont p n).continuousAt.eventually (lt_mem_nhds h)] with y hy hp
  rw [mul_comm]
  exact (div_le_iff₀ (abs_pos.mpr (ne_of_gt hp))).mp hy.le

theorem flat (s : Smooth U u) (b : SideData P u) : Flat P (cofactor u) := by
  intro x hx n i
  have t : ∃ (r : ℝ) (w : Scalar), 0 < r ∧ EqOn w u (ball x r ∩ U) ∧
      ∃ M : ℝ, ∀ᶠ y in 𝓝 x, |(cofactor w).normal (P.n i) y| ≤ |line P i y| * M := by
    rcases (height_closure P i hx).eq_or_lt with h|h
    · have a : x ∈ frontier U := by
        rw [P.isOpen.frontier_eq]
        exact ⟨hx,fun m => (inside P i _ m).ne h⟩
      obtain ⟨r,w,p,c,k,z,_⟩ := b x a n i h.symm
      exact ⟨r,w,p,k,normal_bound r p (normal_smooth c _) (P.normal i) h.symm
        fun y hy d => normal_zero isOpen_ball c hy (P.normal i) d z⟩
    · obtain ⟨r,w,p,c,k⟩ := around_regular s b x hx n
      exact ⟨r,w,p,k,strictly_inside p (normal_smooth c _) h⟩
  obtain ⟨r,w,p,e,M,k⟩ := t
  refine ⟨M, ?_⟩
  filter_upwards [ball_mem_nhds x p,k] with y hy m a
  exact (normal_eq_of_germ
    (e.eventuallyEq_of_mem ((isOpen_ball.inter P.isOpen).mem_nhds ⟨hy,a⟩)) (P.n i)) ▸ m

end Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.SideFlux
