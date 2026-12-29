import Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Uniform

namespace Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Jet
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real
open Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Shared
open scoped ContDiff RealInnerProductSpace
set_option maxHeartbeats 800000
open Arche.Lessons.Astra.AnaPdeHeatAndGrids1 Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Regular
open Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Linear Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Uniform


variable {m l φ w : ℝ → ℝ} {n k i : ℕ} {a r c : ℝ}
variable {F H : ℕ → ℝ → ℝ} {R : ℝ}

def Jets (R : ℝ) : ℕ → (ℕ → ℝ → ℝ) → (ℝ → ℝ) → Prop
  | 0,F,m => UC R F m
  | k+1,F,m => UC R F m ∧ Jets R k (fun j => deriv (F j)) (deriv m)

theorem val (h : Jets R k F m) : UC R F m := by
  cases k with
  | zero => exact h
  | succ k => exact (show _ ∧ _ from h).1

theorem down (h : Jets R (k+1) F m) : Jets R k (fun j => deriv (F j)) (deriv m) :=
  (show _ ∧ _ from h).2

theorem less (h : Jets R (k+1) F m) : Jets R k F m := by
  induction k generalizing F m with
  | zero => exact val h
  | succ k ih => exact ⟨val h,ih (down h)⟩

theorem plus (h : Jets R k F m) (g : Jets R k H l)
    (u : ∀ j, Sm (F j)) (v : Sm m) (z : ∀ j, Sm (H j)) (e : Sm l) :
    Jets R k (fun j x => F j x + H j x) (fun x => m x + l x) := by
  induction k generalizing F m H l with
  | zero => exact sumUC h g
  | succ k ih =>
    refine ⟨sumUC (val h) (val g),?_⟩
    simp only [ddAdd v e,fun j => ddAdd (u j) (z j)]
    exact ih (down h) (down g) (fun j => smD (u j)) (smD v) (fun j => smD (z j)) (smD e)

theorem scale (h : Jets R k F m) (c : ℝ) :
    Jets R k (fun j x => c * F j x) (fun x => c * m x) := by
  induction k generalizing F m with
  | zero => exact multUC h c
  | succ k ih =>
    refine ⟨multUC (val h) c,?_⟩
    simp only [deriv_const_mul_field']
    exact ih (down h)

theorem flip (h : Jets R k F m) :
    Jets R k (fun j x => F j (-x)) (fun x => m (-x)) := by
  have rule (f : ℝ → ℝ) : deriv (fun x => f (-x)) = fun x => -1 * deriv f (-x) := by
    funext; rw [deriv_comp_neg];ring
  induction k generalizing F m with
  | zero => exact negUC h
  | succ k ih =>
    refine ⟨negUC (val h),?_⟩
    simp only [rule]
    exact scale (ih (down h)) (-1)

theorem variable_mul (h : Jets R k F m) (u : ∀ j, Sm (F j)) (v : Sm m) (r : 0 ≤ R) :
    Jets R k (fun j x => x * F j x) (fun x => x * m x) := by
  have rule {f : ℝ → ℝ} (t : Sm f) :
      deriv (fun x => x*f x) = fun x => f x + x * deriv f x := by
    funext x; simpa using! ((hasDerivAt_id' x).mul (diff t x)).deriv
  induction k generalizing F m with
  | zero => exact varUC h r
  | succ k ih =>
    refine ⟨varUC (val h) r,?_⟩
    simp only [rule v,fun j => rule (u j)]
    exact plus (less h) (ih (down h) (fun j => smD (u j)) (smD v)) u v
      (fun j => contDiff_id.mul (smD (u j))) (contDiff_id.mul (smD v))

theorem average (h : Jets R k F m) (u : ∀ j, Sm (F j)) (v : Sm m)
    (hw : Sm w) (hp : Sm φ) (le : ∀ s ∈ Icc 0 a, |φ s| ≤ 1) :
    Jets R k (fun j => mix a w φ (F j)) (mix a w φ m) := by
  induction k generalizing F m w with
  | zero => exact mixUC h u v hw hp le
  | succ k ih =>
    refine ⟨mixUC (val h) u v hw hp le,?_⟩
    simp only [mixD a hw hp v,fun j => mixD a hw hp (u j)]
    exact ih (down h) (fun j => smD (u j)) (smD v) (hw.mul hp)
end
end Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Jet

