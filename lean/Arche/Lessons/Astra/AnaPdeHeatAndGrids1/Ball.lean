import Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Moving
import Arche.Lessons.Pde.MeanValue

namespace Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Ball
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real
open Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Shared
open scoped ContDiff RealInnerProductSpace
set_option maxHeartbeats 800000


variable {n : ℕ} {u v U V : Field n} {c t r a : ℝ} {x : E n}

def sample (u : Field n) (x : E n) (s : ℝ) (y : E n) := u (x+y) (max s 0)

def rim (u : Field n) (x : E n) (s r : ℝ) :=
  r^(n-1) * ∫ θ : S n, sample u x s (r • θ.val) ∂σ n

def shrinking (u : Field n) (x : E n) (a c t : ℝ) :=
  ∫ r in (0:ℝ)..(a-c*t), rim u x t r

theorem sample_cont (h : C u) (x : E n) : Continuous (uncurry (sample u x)) :=
  h.comp_continuous ((continuous_const.add continuous_snd).prodMk
    (continuous_fst.max continuous_const)) (fun z => ⟨mem_univ _,show 0 ≤ max z.1 0 from le_max_right _ _⟩)

theorem slice (h : C u) (x : E n) (t : ℝ) : Continuous (sample u x t) :=
  (sample_cont h x).comp (continuous_const.prodMk continuous_id)

theorem rim_cont (h : C u) (x : E n) : Continuous (uncurry (rim u x)) := by
  let F (z : ℝ × ℝ) (θ : S n) := sample u x z.1 (z.2 • θ.val)
  have f : Continuous (uncurry F) := (sample_cont h x).comp
    (continuous_fst.fst.prodMk (continuous_fst.snd.smul (continuous_subtypeVal.comp continuous_snd)))
  have cc := continuous_parametric_integral_of_continuous (μ := σ n) f isCompact_univ
  rw [Measure.restrict_univ] at cc
  exact (continuous_snd.pow _).mul cc

theorem shrink_cont (h : C u) (x : E n) (a c : ℝ) : Continuous (shrinking u x a c) :=
  Moving.continuous_radius (rim_cont h x) (by fun_prop)

theorem as_ball [NeZero n] (h : C u) (x : E n) (t : ℝ) (hr : 0 < r) :
    (∫ y in (0:ℝ)..r, rim u x t y) =
      ∫ y in ball (0 : E n) r, sample u x t y :=
  (Arche.Lessons.Pde.MeanValue.polar _ (slice h x t) hr).symm

theorem fixed [NeZero n] (h : C u) (g : C v)
    (d : ∀ x t, 0 < t → HasDerivAt (u x) (v x t) t)
    (x : E n) (ht : 0 < t) (hr : 0 < r) :
    HasDerivAt (fun s => ∫ y in (0:ℝ)..r, rim u x s y)
      (∫ y in ball (0 : E n) r, v (x+y) t) t := by
  let J := Icc (t/2) (t+1)
  have hj : J ∈ 𝓝 t := Icc_mem_nhds (half_lt_self ht) (by linarith)
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod (isCompact_closedBall (0 : E n) r)).exists_bound_of_continuousOn
    (s := J ×ˢ closedBall (0 : E n) r) (sample_cont g x).continuousOn
  have int : IntegrableOn (sample u x t) (ball 0 r) :=
    ((slice h x t).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have bd : IntegrableOn (fun _ : E n => B) (ball 0 r) := integrableOn_const measure_ball_lt_top.ne
  have R := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (ball (0 : E n) r)) (F := sample u x) (F' := sample v x)
    hj (Eventually.of_forall fun s => (slice h x s).aestronglyMeasurable) int
      (slice g x t).aestronglyMeasurable (by
        filter_upwards [ae_restrict_mem measurableSet_ball] with y hy s hs
        exact hB (s,y) ⟨hs,ball_subset_closedBall hy⟩) bd (by
        filter_upwards with y s hs
        have p := (half_pos ht).trans_le hs.1
        rw [show sample v x s y = v (x+y) s from by rw [sample,max_eq_left p.le]]
        exact (d (x+y) s p).congr_of_eventuallyEq
          (Eventually.mono (Ioi_mem_nhds p) fun a ha => by
            change u (x+y) (max a 0) = u (x+y) a
            rw [max_eq_left (le_of_lt ha)]))
  have b := R.2
  rw [show sample v x t = fun y => v (x+y) t by funext;rw [sample,max_eq_left ht.le]] at b
  exact b.congr_of_eventuallyEq (Eventually.of_forall fun s => as_ball h x s hr)

theorem moving_ball [NeZero n] (h : C u) (g : C v)
    (d : ∀ x t, 0 < t → HasDerivAt (u x) (v x t) t)
    (x : E n) (ht : 0 < t) (hr : 0 < a-c*t) :
    HasDerivAt (shrinking u x a c)
      ((∫ y in ball (0 : E n) (a-c*t), v (x+y) t) + (-c)*rim u x t (a-c*t)) t :=
  Moving.moving (rim_cont h x) (fixed h g d x ht hr)
end
end Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Ball

