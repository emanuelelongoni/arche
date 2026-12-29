import Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Kernel

namespace Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Off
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


variable {n : ℕ} {u v : Field n} {h : E n → ℝ} {c t r : ℝ} {x : E n}

variable {f g : E n → ℝ} {R : ℝ}

theorem mean_off (p : Supported R h) (x : E n) (hr : ‖x‖+R < r) : mean h x r = 0 := by
  have z (θ : S n) : h (x+r • θ.val) = 0 := by
    have le := norm_sub_le (x+r • θ.val) x
    rw [add_sub_cancel_left,norm_smul,mem_sphere_zero_iff_norm.mp θ.property,
      mul_one,Real.norm_eq_abs] at le
    exact p _ (by linarith [le_abs_self r])
  simp only [mean,z,integral_zero,zero_div]

theorem oddW (hn : 2 ≤ n) (o : Odd n) (hc : 0 < c) (s : ContDiff ℝ ∞ h)
    (p : Supported R h) (x : E n) (ht : 0 < t) (hR : ‖x‖ + R < c*t) :
    W c h x t = 0 := by
  have g : G n (mean h x) =ᶠ[𝓝 (c*t)] (fun _ => 0) := by
    filter_upwards [Ioi_mem_nhds hR] with y hy
    simp [G,o,mean_off p x hy]
  have z (i : ℕ) : lower^[i] (fun _ => 0) = fun _ => 0 := by
    induction i with
    | zero => rfl
    | succ i ih => rw [iterate_succ_apply',ih];funext;simp [Shared.lower]
  rw [formulaW hn hc s x ht,formula,(lower_congr _ g).eq_of_nhds,z,zero_div]

theorem odd_wave (hn : 2 ≤ n) (o : Odd n) (hc : 0 < c)
    (s : ContDiff ℝ ∞ f) (z : ContDiff ℝ ∞ g) (p : Supported R f) (q : Supported R g)
    (x : E n) (ht : 0 < t) (hR : ‖x‖+R < c*t) : wave c f g x t = 0 := by
  have ev : W c f x =ᶠ[𝓝 t] (fun _ => 0) := by
    filter_upwards [Ioi_mem_nhds ht,(show Continuous (fun t => c*t) by fun_prop).continuousAt.eventually
      (lt_mem_nhds hR)] with y hy h
    exact oddW hn o hc s p x hy h
  rw [wave,dt,ev.deriv_eq,oddW hn o hc z q x ht hR]
  simp

theorem Wnull (h : E n → ℝ) (x : E n) (c : ℝ) (all : ∀ r, mean h x r = 0) :
    W c h x = fun _ => 0 := by
  have z : mean (fun _ : E n => 0) x = fun _ => 0 := by funext;simp [mean]
  funext t
  rw [W,funext all,← z]
  exact congrFun (congrFun (Wzero (n := n) c) x) t

theorem all_quiet (f g : E n → ℝ) (x : E n) (c : ℝ)
    (p : ∀ r, mean f x r = 0) (q : ∀ r, mean g x r = 0) (t : ℝ) : wave c f g x t = 0 := by
  rw [wave,dt,Wnull f x c p,Wnull g x c q];simp

theorem nonzero_radius [NeZero n] (s : Continuous h) (p : Supported R h) (a : R ≤ 0) :
    h = fun _ => 0 := by
  have e : EqOn h (fun _ => 0) {0}ᶜ := fun x hx =>
    p x (a.trans_lt (norm_pos_iff.mpr hx))
  exact funext fun x => e.closure s continuous_const (dense_compl_singleton (0 : E n) x)
end
end Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Off

