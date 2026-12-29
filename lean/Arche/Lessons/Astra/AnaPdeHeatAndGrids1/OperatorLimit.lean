import Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Jet

namespace Arche.Lessons.Astra.AnaPdeHeatAndGrids1.OperatorLimit
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real
open Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Shared
open scoped ContDiff RealInnerProductSpace
set_option maxHeartbeats 800000
open Arche.Lessons.Astra.AnaPdeHeatAndGrids1 Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Regular
open Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Linear Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Uniform
open Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Jet


variable {m l φ w : ℝ → ℝ} {n k i : ℕ} {a r c : ℝ}
variable {F H : ℕ → ℝ → ℝ} {R : ℝ}

theorem jBase (n) (h : Jets R k F m) (u : ∀ j, Sm (F j)) (v : Sm m) :
    Jets R k (fun j => base n (F j)) (base n m) := by
  by_cases a : Odd n
  · simpa only [base,a,ite_true] using h
  · simp only [base,ite_eq_right a]
    exact average h u v (by unfold Sm;fun_prop) (by unfold Sm;fun_prop)
      (fun s _ => Real.abs_sin_le_one s)

theorem jA (n) (h : Jets R (k+2) F m) (u : ∀ j, Sm (F j)) (v : Sm m) :
    Jets R k (fun j => A n (F j)) (A n m) := by
  have hh := down (down h)
  have f := fun j => smD (smD (u j))
  have g := smD (smD v)
  have hh' := average (w := fun _ => 1) (φ := id) (a := 1) hh f g
    contDiff_const contDiff_id (fun s hs => by rw [id_eq,abs_of_nonneg hs.1];exact hs.2)
  exact plus hh (scale hh' ((n:ℝ)-1)) f g
    (fun j => contDiff_const.mul (smMix _ contDiff_const contDiff_id (f j)))
    (contDiff_const.mul (smMix _ contDiff_const contDiff_id g))

theorem jCore (i) (h : Jets R (k+i) F m) (u : ∀ j, Sm (F j)) (v : Sm m) (r : 0 ≤ R) :
    Jets R k (fun j => core i (F j)) (core i m) := by
  induction i generalizing F m with
  | zero => exact variable_mul h u v r
  | succ i ih =>
    have step : Jets R (k+i) (fun j => raise i (F j)) (raise i m) :=
      plus (scale (less h) (2*(i:ℝ)+3))
        (variable_mul (down h) (fun j => smD (u j)) (smD v) r)
        (fun j => contDiff_const.mul (u j)) (contDiff_const.mul v)
        (fun j => contDiff_id.mul (smD (u j))) (contDiff_id.mul (smD v))
    exact ih step (fun j => smRaise i (u j)) (smRaise i v)

theorem jL (n) (h : Jets R (k+N n) F m) (u : ∀ j, Sm (F j)) (v : Sm m) (r : 0 ≤ R) :
    Jets R k (fun j => L n (F j)) (L n m) := by
  have corelim := jCore (N n) (jBase n h u v) (fun j => smBase n (u j)) (smBase n v) r
  unfold L
  simpa only [div_eq_inv_mul] using scale corelim (df (n-2))⁻¹
end
end Arche.Lessons.Astra.AnaPdeHeatAndGrids1.OperatorLimit

