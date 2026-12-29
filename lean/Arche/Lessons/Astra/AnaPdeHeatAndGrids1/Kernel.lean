import Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Darboux
import Arche.Lessons.Astra.AnaPdeHeatAndGrids1.SpaceOp
import Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Formula
import Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Extension

namespace Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Kernel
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


variable {n : ℕ} {u v : Field n} {h : E n → ℝ} {c t r : ℝ} {x : E n}

theorem smW (c : ℝ) (s : ContDiff ℝ ∞ h) : Smooth (W c h) :=
  ((smLF (smMean s)).comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd))).div_const _

theorem W0 [NeZero n] (hn : 2 ≤ n) (c : ℝ) (s : ContDiff ℝ ∞ h) (x : E n) :
    W c h x 0 = 0 := by
  rw [W,mul_zero,(init hn (sliceT (smMean s) x)).1,zero_div]

theorem formulaW (hn : 2 ≤ n) (hc : 0 < c) (s : ContDiff ℝ ∞ h) (x : E n)
    (ht : 0 < t) : W c h x t = formula c h x t := by
  rw [W,Formula.literal hn (sliceT (smMean s) x) (mul_pos hc ht)]
  unfold formula
  ring

theorem dxW (c : ℝ) (s : ContDiff ℝ ∞ h) (i : Fin n) : dx i (W c h) = W c (D i h) := by
  let U := fun x => L n (mean h x)
  have su := smLF (smMean s)
  have rwU : dx i U = fun x => L n (mean (D i h) x) := by
    unfold U;rw [dxL (smMean s),dxMean s]
  funext x t
  have eq := congrFun (congrFun (dxScale i su c⁻¹) x) (c*t)
  change dx i (fun x r => c⁻¹ * U x r) x (c*t) = c⁻¹ * dx i U x (c*t) at eq
  rw [rwU] at eq
  simp only [W,dx,div_eq_inv_mul]
  exact eq

theorem Wadd {g : E n → ℝ} (c : ℝ) (s : ContDiff ℝ ∞ h) (v : ContDiff ℝ ∞ g) :
    W c (fun y => h y + g y) = fun x r => W c h x r + W c g x r := by
  have eq (x) : mean (fun y => h y + g y) x = fun t => mean h x t + mean g x t := by
    funext t
    have int {h : E n → ℝ} (u : Continuous h) :
        Integrable (fun θ : S n => h (x+t • θ.val)) (σ n) :=
      (show Continuous (fun θ : S n => h (x+t • θ.val)) by fun_prop).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [mean,mean,mean,integral_add (int s.continuous) (int v.continuous),add_div]
  funext x r
  unfold W
  rw [eq,Ladd _ (sliceT (smMean s) x) (sliceT (smMean v) x),add_div]

theorem Wzero (c : ℝ) : W c (fun _ : E n => 0) = fun _ _ => 0 := by
  have eq := Wadd (n := n) (h := fun _ => 0) (g := fun _ => 0) c contDiff_const contDiff_const
  simp only [zero_add] at eq
  funext x r
  have a := congrFun (congrFun eq x) r
  exact (add_eq_left.mp a.symm)

theorem lapW (c : ℝ) (s : ContDiff ℝ ∞ h) : lap (W c h) = W c (Δ h) := by
  have v (B : Finset (Fin n)) :
      W c (fun y => ∑ i ∈ B, D i (D i h) y) = fun x r =>
      ∑ i ∈ B, W c (D i (D i h)) x r := by
    induction B using Finset.induction_on with
    | empty => simp only [Finset.sum_empty,Wzero]
    | @insert i B hi ih =>
      simp only [Finset.sum_insert hi]
      rw [Wadd _ (smDir (smDir s i) i) (ContDiff.sum fun j _ => smDir (smDir s j) j),ih]
  funext x r
  simp only [lap,dxW c s,fun i => dxW c (smDir s i) i]
  exact (congrFun (congrFun (v Finset.univ) x) r).symm

theorem first (hc : 0 < c) (s : ContDiff ℝ ∞ h) (x : E n) :
    dt (W c h) x = fun t => deriv (L n (mean h x)) (c*t) := by
  have a := smL n (sliceT (smMean s) x)
  funext t
  have d := (((diff a (c*t)).comp t ((hasDerivAt_id' t).const_mul c)).div_const c).deriv
  simpa only [mul_one,mul_div_cancel_right₀ _ hc.ne'] using! d

theorem initial [NeZero n] (hn : 2 ≤ n) (hc : 0 < c) (s : ContDiff ℝ ∞ h) (x : E n) :
    dt (W c h) x 0 = h x := by
  simp only [first hc s,mul_zero,(init hn (sliceT (smMean s) x)).2,mean0]

def Equation (c : ℝ) (u : Field n) := dt (dt u) = fun x t => c^2 * lap u x t

theorem solves [NeZero n] (hn : 2 ≤ n) (hc : 0 < c) (s : ContDiff ℝ ∞ h) :
    Equation c (W c h) := by
  unfold Equation
  funext x t
  have a := smL n (sliceT (smMean s) x)
  have d := ((diff (smD a) (c*t)).comp t ((hasDerivAt_id' t).const_mul c)).deriv
  have law : deriv (deriv (L n (mean h x))) = L n (A n (mean h x)) :=
    Extension.law hn (sliceT (smMean s) x) (Surface.even s.continuous x)
  change deriv (dt (W c h) x) t = _
  rw [first hc s,lapW c s]
  erw [d]
  rw [law,darboux hn s,W]
  field_simp
end
end Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Kernel

