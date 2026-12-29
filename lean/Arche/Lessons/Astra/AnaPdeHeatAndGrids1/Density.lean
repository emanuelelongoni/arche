import Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Difference
import Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Flux

namespace Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Density
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real
open Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Shared
open scoped ContDiff RealInnerProductSpace
set_option maxHeartbeats 800000
open Arche.Lessons.Astra.AnaPdeHeatAndGrids1 Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Difference Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Flux


variable {n : ℕ} {u v U V : Field n} {c t r a : ℝ} {x : E n}

def density (c : ℝ) (u v : Field n) (x : E n) (t : ℝ) :=
  (v x t ^ 2 + c^2 * ∑ i, dx i u x t ^ 2) / 2

def rate (c : ℝ) (u v : Field n) (x : E n) (t : ℝ) :=
  ∑ i, c^2 * (dx i v x t * dx i u x t + v x t * dx i (dx i u) x t)

theorem denC (s : PDE c u v) : C (density c u v) :=
  ((s.cv.pow 2).add (continuousOn_const.mul
    (continuousOn_finsetSum _ fun i _ => (s.cx i).pow 2))).div_const 2

theorem rateC (s : PDE c u v) : C (rate c u v) :=
  continuousOn_finsetSum Finset.univ fun i _ => (continuousOn_const (c := c^2)).mul
    (((s.cxv i).mul (s.cx i)).add (s.cv.mul (s.cxx i i)))

theorem denD (s : PDE c u v) (x : E n) (t : ℝ) (ht : 0 < t) :
    HasDerivAt (density c u v x) (rate c u v x t) t := by
  have v' := ((s.eqn x t ht.le).hasDerivAt (Ici_mem_nhds ht)).pow 2
  have x' := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    ((s.mixed i x t ht.le).hasDerivAt (Ici_mem_nhds ht)).pow 2
  refine HasDerivAt.congr_deriv ((v'.add (x'.const_mul (c^2))).div_const 2) ?_
  unfold rate lap
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_add,Finset.sum_add_distrib,
    ← Finset.mul_sum]
  have e : (∑ i, 2 * dx i u x t * dx i v x t) =
      2 * ∑ i, dx i v x t * dx i u x t := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [e]
  ring

theorem estimate (c : ℝ) (u v : Field n) (x : E n) (t : ℝ) :
    v x t ^ 2 / 2 ≤ density c u v x t := by
  unfold density
  gcongr; exact le_add_of_nonneg_right (by positivity)

theorem den0 (_s : PDE c u v) (a : ∀ x, u x 0 = 0) (d : ∀ x, v x 0 = 0) (x : E n) :
    density c u v x 0 = 0 := by
  simp [density,dx,a,d]

def current (c : ℝ) (u v : Field n) (t : ℝ) (i : Fin n) (x : E n) :=
  c^2 * (v x t * dx i u x t)

theorem smooth_current (s : PDE c u v) (ht : 0 ≤ t) (i) :
    ContDiff ℝ 1 (current c u v t i) :=
  contDiff_const.mul ((s.speed t ht).mul (spaceX s ht i))

theorem as_div (s : PDE c u v) (ht : 0 ≤ t) (x : E n) :
    rate c u v x t = ∑ i, D i (current c u v t i) x := by
  apply Finset.sum_congr rfl
  intro i _
  have f := ((s.speed t ht).differentiable one_ne_zero x).hasFDerivAt
  have g := ((spaceX s ht i).differentiable one_ne_zero x).hasFDerivAt
  have p := ((f.mul g).const_smul (c^2)).fderiv
  unfold D current
  erw [p]
  simp [dx]
  ring

theorem unit_sum (θ : S n) : ∑ i, (θ.val i)^2 = 1 := by
  have d := (b n).sum_inner_mul_inner θ.val θ.val
  simpa [b,EuclideanSpace.inner_single_left,EuclideanSpace.inner_single_right,
    real_inner_self_eq_norm_sq,mem_sphere_zero_iff_norm.mp θ.property,sq] using d

theorem sign (hc : 0 < c) (u v : Field n) (t : ℝ) (x : E n) (θ : S n) :
    (∑ i, current c u v t i x * θ.val i) + (-c)*density c u v x t ≤ 0 := by
  have h : 0 ≤ ∑ i, (v x t * θ.val i - c * dx i u x t)^2 := by positivity
  simp only [sub_sq,mul_pow,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum,unit_sum] at h
  have e : (∑ i, current c u v t i x * θ.val i) =
      (c/2) * ∑ i, 2 * (v x t * θ.val i) * (c * dx i u x t) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _;unfold current; ring
  unfold density
  rw [e]
  nlinarith [mul_nonneg hc.le h]
end
end Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Density

