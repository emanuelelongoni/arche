import Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Regular

namespace Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Linear
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real
open Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Shared
open scoped ContDiff RealInnerProductSpace
set_option maxHeartbeats 800000
open Arche.Lessons.Astra.AnaPdeHeatAndGrids1 Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Regular


variable {m l φ w : ℝ → ℝ} {n k i : ℕ} {a r c : ℝ}

theorem ddAdd (h : Sm m) (g : Sm l) :
    deriv (fun x => m x + l x) = fun x => deriv m x + deriv l x := by
  funext x
  exact ((diff h x).add (diff g x)).deriv

theorem mix_add (a) (hw : Sm w) (hp : Sm φ) (h : Sm m) (g : Sm l) :
    mix a w φ (fun x => m x + l x) = fun x => mix a w φ m x + mix a w φ l x := by
  funext x
  have int {m} (t : Sm m) :
      IntegrableOn (fun s => w s * m (x * φ s)) (Icc 0 a) :=
    (hw.continuous.mul (t.continuous.comp (continuous_const.mul hp.continuous))).continuousOn.integrableOn_compact
      isCompact_Icc
  simp only [mix,mul_add,integral_add (int h) (int g)]

theorem base_add (n) (h : Sm m) (g : Sm l) :
    base n (fun x => m x + l x) = fun x => base n m x + base n l x := by
  unfold base;split
  · rfl
  · exact mix_add _ (by unfold Sm; fun_prop) (by unfold Sm;fun_prop) h g

theorem core_add (k) (h : Sm m) (g : Sm l) :
    core k (fun x => m x + l x) = fun x => core k m x + core k l x := by
  induction k generalizing m l with
  | zero => funext; simp [core,mul_add]
  | succ k ih =>
    have e : raise k (fun x => m x + l x) = fun x => raise k m x + raise k l x := by
      funext;unfold raise; rw [ddAdd h g];ring
    change core k (raise k _) = _
    rw [e];exact ih (smRaise k h) (smRaise k g)

theorem Ladd (n) (h : Sm m) (g : Sm l) :
    L n (fun x => m x + l x) = fun x => L n m x + L n l x := by
  funext;unfold L
  rw [base_add _ h g,core_add _ (smBase n h) (smBase n g),add_div]

theorem Aadd (n) (h : Sm m) (g : Sm l) :
    A n (fun x => m x + l x) = fun x => A n m x + A n l x := by
  funext;unfold A
  rw [ddAdd h g,ddAdd (smD h) (smD g), mix_add _ contDiff_const contDiff_id
    (smD (smD h)) (smD (smD g))]
  ring

theorem div_r (h : Sm m) (r : ℝ) :
    r * mix 1 (fun _ => 1) id (deriv (deriv m)) r = deriv m r - deriv m 0 := by
  have hd (s : ℝ) : HasDerivAt (fun s => deriv m (r*s)) (r * deriv (deriv m) (r*s)) s := by
    simpa [Function.comp_def,mul_comm] using
      (diff (smD h) (r*s)).comp s ((hasDerivAt_id' s).const_mul r)
  have hc : Continuous (fun s => r * deriv (deriv m) (r*s)) :=
    continuous_const.mul ((smD (smD h)).continuous.comp (continuous_const.mul continuous_id))
  have a := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun s _ => hd s) (hc.intervalIntegrable _ _)
  simp only [mix,id_eq,one_mul,integral_Icc_eq_integral_Ioc,← integral_const_mul,
    ← intervalIntegral.integral_of_le zero_le_one]
  simpa using a

theorem odd_origin (h : Sm m) (ev : ∀ r, m (-r) = m r) : deriv m 0 = 0 := by
  have d : HasDerivAt (fun x => m (-x)) (-deriv m 0) 0 := by
    simpa [Function.comp_def] using (diff h (-(0:ℝ))).comp 0 (hasDerivAt_id' (0:ℝ)).neg
  rw [show (fun x => m (-x)) = m from funext ev] at d
  linarith [d.deriv]
end
end Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Linear

