import Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Kernel

namespace Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Existence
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

theorem differentiate (s : Smooth u) (h : Equation c u) : Equation c (dt u) := by
  unfold Equation at *
  rw [h]
  funext x t
  change deriv (fun t => c^2 * ∑ i, dx i (dx i u) x t) t = _
  rw [deriv_const_mul_field]
  have d (i : Fin n) : HasDerivAt (dx i (dx i u) x) (dx i (dx i (dt u)) x t) t := by
    have e : dt (dx i (dx i u)) = dx i (dx i (dt u)) := by
      rw [mixed (smX i s),mixed s]
    rw [← e]
    exact diff (sliceT (smX i (smX i s)) x) t
  congr 1
  exact (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => d i)).deriv

theorem addition (s : Smooth u) (z : Smooth v) (a : Equation c u) (d : Equation c v) :
    Equation c (fun x r => u x r + v x r) := by
  unfold Equation at *
  rw [dtAdd s z,dtAdd (smT s) (smT z),a,d]
  funext x r
  simp only [lap,dxAdd _ s z,fun i => dxAdd i (smX i s) (smX i z),
    Finset.sum_add_distrib,mul_add]

theorem pde (s : Smooth u) (a : Equation c u) : PDE c u (dt u) where
  cu := s.continuous.continuousOn
  cv := (smT s).continuous.continuousOn
  cx i := (smX i s).continuous.continuousOn
  cxx i j := (smX i (smX j s)).continuous.continuousOn
  cxv i := (smX i (smT s)).continuous.continuousOn
  space t _ := (sliceX s t).of_le (by simp)
  speed t _ := (sliceX (smT s) t).of_le (by simp)
  time x t _ := (diff (sliceT s x) t).hasDerivWithinAt
  mixed i x t _ := by
    rw [← mixed s];exact (diff (sliceT (smX i s) x) t).hasDerivWithinAt
  eqn x t _ := by
    have b : dt (dt u) x t = c^2 * lap u x t := congrFun (congrFun a x) t
    rw [← b];exact (diff (sliceT (smT s) x) t).hasDerivWithinAt

variable {f g : E n → ℝ}

theorem smoothWave (c) (s : ContDiff ℝ ∞ f) (z : ContDiff ℝ ∞ g) :
    Smooth (wave c f g) := (smT (smW c s)).add (smW c z)

/-- Step 4. -/
theorem existence [NeZero n] (hn : 2 ≤ n) (hc : 0 < c) (s : ContDiff ℝ ∞ f)
    (z : ContDiff ℝ ∞ g) : Solution c f g (wave c f g) := by
  have a := solves hn hc s
  have d := addition (smT (smW c s)) (smW c z) (differentiate (smW c s) a) (solves hn hc z)
  refine ⟨_,pde (smoothWave c s z) d,?_,?_⟩
  · intro x
    rw [wave,initial hn hc s,W0 hn c z,add_zero]
  · intro x
    unfold Equation at a
    unfold wave
    simp only [dtAdd (smT (smW c s)) (smW c z),a,lapW c s,W0 hn c (smLap s),initial hn hc z]
    ring
end
end Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Existence

