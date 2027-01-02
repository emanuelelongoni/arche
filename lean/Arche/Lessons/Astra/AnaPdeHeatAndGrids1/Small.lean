import Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Push

namespace Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Small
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

theorem three (hc : 0 < c) (g : E 3 → ℝ) (x : E 3) (t : ℝ) :
    W c g x t = t * mean g x (c*t) := by
  norm_num [W,L,base,core,N,df,Nat.doubleFactorial,show Odd 3 by decide]
  field_simp

theorem five (hc : 0 < c) (g : E 5 → ℝ) (x : E 5) (t : ℝ) :
    W c g x t = t * mean g x (c*t) + c*t^2/3 * deriv (mean g x) (c*t) := by
  norm_num [W,L,base,core,N,df,Nat.doubleFactorial,show Odd 5 by decide]
  field_simp

theorem two (hc : 0 < c) {g : E 2 → ℝ} (v : ContDiff ℝ ∞ g) (x : E 2)
    (ht : 0 ≤ t) : W c g x t = 1/c *
      ∫ s in (0:ℝ)..c*t, s*mean g x s / Real.sqrt (c^2*t^2-s^2) := by
  rcases ht.eq_or_lt with h|h
  · subst t;simp [W0 (by decide : 2 ≤ 2) c v]
  rw [formulaW (by decide) hc v x h]
  norm_num [formula,G,N,df,Nat.doubleFactorial,show ¬Odd 2 by decide,mul_pow,div_eq_inv_mul]

theorem four (hc : 0 < c) {g : E 4 → ℝ} (v : ContDiff ℝ ∞ g) (p : Supported R g)
    (h : ∀ y, 0 ≤ g y) (nz : g ≠ fun _ => 0) (x : E 4) (hr : ‖x‖+R < c*t) :
    wave c (fun _ => 0) g x t < 0 := by
  simpa [N] using Push.sign (by decide) (by decide) hc v p h nz x hr
end
end Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Small

