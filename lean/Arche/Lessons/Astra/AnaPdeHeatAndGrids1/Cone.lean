import Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Ball
import Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Density

namespace Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Cone
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real
open Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Shared
open scoped ContDiff RealInnerProductSpace
set_option maxHeartbeats 800000
open Arche.Lessons.Astra.AnaPdeHeatAndGrids1 Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Difference Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Flux
open Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Ball Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Density


variable {n : ℕ} {u v U V : Field n} {c t r a : ℝ} {x : E n}

variable [NeZero n]

theorem outward (s : PDE c u v) (hc : 0 < c) (x : E n) (ht : 0 ≤ t) (hr : 0 < r) :
    (∫ y in ball (0 : E n) r, rate c u v (x+y) t) + (-c)*rim (density c u v) x t r ≤ 0 := by
  let f (θ : S n) := ∑ i, current c u v t i (x+r • θ.val) * θ.val i
  let g (θ : S n) := sample (density c u v) x t (r • θ.val)
  have cf : Continuous f := by
    apply continuous_finsetSum
    intro i _
    have ct := (smooth_current s ht i).continuous
    fun_prop
  have cg : Continuous g := (Ball.slice (denC s) x t).comp
    (by fun_prop)
  have p : (∫ y in ball (0 : E n) r, rate c u v (x+y) t) =
      r^(n-1) * ∫ θ : S n, f θ ∂σ n := by
    simp_rw [as_div s ht]
    exact flux x hr (smooth_current s ht)
  rw [p]
  change _ + -c * (r^(n-1) * ∫ θ : S n, g θ ∂σ n) ≤ _
  rw [mul_left_comm (-c),← mul_add,← integral_const_mul,← integral_add]
  · apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
    apply integral_nonpos
    intro θ
    dsimp only [Pi.zero_apply,g,f,sample]
    rw [max_eq_left ht]
    exact Density.sign hc _ _ _ _ _
  · exact cf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · exact (continuous_const.mul cg).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

theorem falls (s : PDE c u v) (hc : 0 < c) (x : E n) (ht : 0 ≤ t) (hr : 0 < a-c*t) :
    shrinking (density c u v) x a c t ≤ shrinking (density c u v) x a c 0 := by
  have d (z : ℝ) (hz : z ∈ interior (Icc 0 t)) :
      DifferentiableAt ℝ (shrinking (density c u v) x a c) z ∧
        deriv (shrinking (density c u v) x a c) z ≤ 0 := by
    rw [interior_Icc] at hz
    have r : 0 < a-c*z := by nlinarith [hz.2]
    have p := moving_ball (denC s) (rateC s) (denD s) x hz.1 r
    exact ⟨p.differentiableAt,p.deriv.symm ▸ outward s hc x hz.1.le r⟩
  have b := antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
    (shrink_cont (denC s) x a c).continuousOn
    (fun z hz => (d z hz).1.differentiableWithinAt) (fun z hz => (d z hz).2)
  exact b (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht

theorem velocity_zero (s : PDE c u v) (hc : 0 < c)
    (p : ∀ x, u x 0 = 0) (q : ∀ x, v x 0 = 0) (x : E n) (ht : 0 ≤ t) :
    v x t = 0 := by
  let a := 1+c*t
  have hr : 0 < a-c*t := by unfold a;linarith
  have ha : 0 < a-c*0 := by unfold a;nlinarith [mul_nonneg hc.le ht]
  have low := falls s hc x ht hr
  unfold shrinking at low
  rw [as_ball (denC s) x t hr,as_ball (denC s) x 0 ha] at low
  have z : sample (density c u v) x 0 = 0 := by
    funext y;simp [sample,den0 s p q]
  simp only [z,Pi.zero_apply,integral_zero] at low
  let F := sample (density c u v) x t
  have pos : 0 ≤ F := by
    intro y
    exact (by positivity : 0 ≤ v (x+y) (max t 0)^2 / 2).trans (estimate c u v _ _)
  have ct := Ball.slice (denC s) x t
  have int : IntegrableOn F (ball 0 (a-c*t)) :=
    (ct.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have ae := (integral_eq_zero_iff_of_nonneg pos int).mp (le_antisymm low (integral_nonneg pos))
  have b : F 0 = 0 := Measure.eqOn_open_of_ae_eq ae isOpen_ball ct.continuousOn
    continuousOn_const (mem_ball_self hr)
  simp only [F,sample,add_zero,max_eq_left ht] at b
  nlinarith [estimate c u v x t]

theorem vanish (s : PDE c u v) (hc : 0 < c)
    (p : ∀ x, u x 0 = 0) (q : ∀ x, v x 0 = 0) (x : E n) (ht : 0 ≤ t) :
    u x t = 0 := by
  have d (y) (hy : 0 ≤ y) : HasDerivWithinAt (u x) 0 (Ici 0) y := by
    simpa only [velocity_zero s hc p q x hy] using s.time x y hy
  have a := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f := u x) (f' := fun _ => 0) ht
    (fun y hy => (d y hy.1).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun y hy => (d y hy.1.le).hasDerivAt (Ici_mem_nhds hy.1)) intervalIntegrable_const
  simpa [p] using a.symm

/-- Step 5. There are no bounds on growth at spatial infinity. -/
theorem unique {f g : E n → ℝ} (hc : 0 < c)
    (h : Solution c f g u) (k : Solution c f g U) (x : E n) (ht : 0 ≤ t) :
    u x t = U x t := by
  obtain ⟨v,p,a,b⟩ := h
  obtain ⟨V,q,d,e⟩ := k
  exact sub_eq_zero.mp (vanish (difference p q) hc (fun y => by simp [minus,a,d])
    (fun y => by simp [minus,b,e]) x ht)
end
end Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Cone

