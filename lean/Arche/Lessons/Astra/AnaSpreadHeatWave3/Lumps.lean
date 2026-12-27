import Arche.Lessons.Astra.AnaSpreadHeatWave3.Peaks
import Arche.Lessons.Pde.HeatKernel

open Real Set Filter Topology
noncomputable section
namespace Arche.Lessons.Astra.AnaSpreadHeatWave3.Lumps
open Shared
open Arche.Lessons.Pde.HeatKernel (factor coeff firstFactor timeFactor)

private lemma eqK : K = factor := by
  funext t x
  unfold K factor
  rw [one_div,show -x^2/(4*t) = -(1/(4*t))*x^2 by ring]

private lemma mid (t : ℝ) : u 0 t = 2*K t 1 := by
  norm_num [u,K]
  ring

private lemma midPos {t : ℝ} (ht : 0 < t) : 0 < u 0 t := by
  rw [mid,K]
  positivity

private lemma dt {t : ℝ} (ht : 0 < t) :
    HasDerivAt (u 0) ((-1/(2*t)+1/(4*t^2))*u 0 t) t := by
  rw [show u 0 = fun s => 2*factor s 1 from funext fun s => by rw [mid,eqK]]
  convert! (timeFactor ht 1).const_mul 2 using 1
  unfold coeff
  ring

private lemma logTime {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => log (u 0 s)) (-1/(2*t)+1/(4*t^2)) t := by
  simpa only [mul_div_cancel_right₀ _ (midPos ht).ne'] using (dt ht).log (midPos ht).ne'

private lemma warming {t : ℝ} (ht : 0 < t) : 0 < deriv (u 0) t ↔ t < 1/2 := by
  rw [(dt ht).deriv,mul_pos_iff_of_pos_right (midPos ht)]
  field_simp
  constructor <;> intro <;> linarith

private lemma warmest (t : ℝ) (ht : 0 < t) (ne : t ≠ 1/2) : u 0 t < u 0 (1/2) := by
  have c : ContinuousOn (fun s => log (u 0 s)) (Ioi 0) :=
    fun _ hs => (logTime hs).continuousAt.continuousWithinAt
  apply (log_lt_log_iff (midPos ht) (midPos (by norm_num))).mp
  rcases lt_or_gt_of_ne ne with e|e
  · have m : StrictMonoOn (fun s => log (u 0 s)) (Ioc 0 (1/2)) := by
      apply strictMonoOn_of_deriv_pos (convex_Ioc _ _) (c.mono Ioc_subset_Ioi_self)
      rw [interior_Ioc]
      intro s hs
      rw [(logTime hs.1).deriv]
      have h := hs.1
      field_simp
      linarith [hs.2]
    exact m ⟨ht,e.le⟩ ⟨by norm_num,le_rfl⟩ e
  · have m : StrictAntiOn (fun s => log (u 0 s)) (Ici (1/2)) := by
      apply strictAntiOn_of_deriv_neg (convex_Ici _) (c.mono (Ici_subset_Ioi.mpr (by norm_num)))
      rw [interior_Ici]
      intro s hs
      have h : 0 < s := lt_trans (by norm_num : (0:ℝ)<1/2) hs
      rw [(logTime h).deriv]
      field_simp
      linarith [show 1/2 < s from hs]
    exact m (by simp) e.le e

private def slope (t x : ℝ) := -(1/(2*t))*x*K t x

private lemma dK (t x : ℝ) : HasDerivAt (K t) (slope t x) x := by
  rw [slope,eqK]
  exact firstFactor _ _

private lemma ddK {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (slope t) (coeff t x*K t x) x := by
  convert! ((hasDerivAt_id' x).const_mul (-(1/(2*t)))).mul (dK t x) using 1
  unfold coeff slope
  field_simp
  ring

private lemma shifts {f : ℝ → ℝ} {x l r : ℝ}
    (a : HasDerivAt f l (x-1)) (b : HasDerivAt f r (x+1)) :
    deriv (fun y => f (y-1)+f (y+1)) x = l+r := by
  have d := (a.comp (h := fun y => y-1) x ((hasDerivAt_id' x).sub_const 1)).add
    (b.comp (h := fun y => y+1) x ((hasDerivAt_id' x).add_const 1))
  rw [mul_one,mul_one] at d
  exact d.deriv

private lemma bend {t : ℝ} (ht : 0 < t) :
    deriv (fun x => u x t) 0 = 0 ∧
    deriv (deriv (fun x => u x t)) 0 = deriv (u 0) t := by
  have first : deriv (fun x => u x t) = fun x => slope t (x-1)+slope t (x+1) := by
    funext x
    exact shifts (x := x) (dK t _) (dK t _)
  rw [first,(dt ht).deriv]
  constructor
  · norm_num [slope,K]
  · rw [shifts (x := 0) (ddK ht _) (ddK ht _)]
    norm_num [coeff,u]
    ring

def ratio (t : ℝ) := u 0 t/(2*K t 0)

private lemma compare {t : ℝ} (ht : 0 < t) : ratio t = exp (-1/(4*t)) := by
  have hp : 0 < √(4*π*t) := by positivity
  rw [ratio,mid]
  norm_num [K]
  field_simp

private lemma approx : ratio 25 = exp (-1/100) ∧ 0.990 < ratio 25 ∧ ratio 25 < 0.9901 := by
  rw [compare (by norm_num : (0:ℝ) < 25),show (4:ℝ)*25=100 by norm_num]
  refine ⟨rfl,?_,?_⟩
  · linarith [add_one_lt_exp (by norm_num : (-1:ℝ)/100 ≠ 0)]
  · rw [neg_div,exp_neg,inv_lt_iff_one_lt_mul₀ (exp_pos _)]
    linarith [add_one_le_exp ((1:ℝ)/100)]

private lemma cooling {t : ℝ} (ht : 0 < t) : deriv (u 0) t < 0 ↔ 1/2 < t := by
  rw [(dt ht).deriv]
  have e (a : ℝ) : a * u 0 t < 0 ↔ a < 0 := by
    constructor
    · intro ha
      exact neg_of_mul_neg_left ha (midPos ht).le
    · exact fun ha => mul_neg_of_neg_of_pos ha (midPos ht)
  rw [e]
  field_simp
  constructor <;> intro <;> linarith

private lemma level {t : ℝ} (ht : 0 < t) : deriv (u 0) t = 0 ↔ t = 1/2 := by
  constructor
  · intro h
    exact le_antisymm (le_of_not_gt fun p => (cooling ht).mpr p |>.ne h)
      (le_of_not_gt fun p => (warming ht).mpr p |>.ne' h)
  · intro h
    exact le_antisymm (le_of_not_gt fun p => ((warming ht).mp p).ne h)
      (le_of_not_gt fun p => ((cooling ht).mp p).ne' h)

theorem certificate :
    (∀ t : ℝ, 0 < t → t ≠ 1/2 → u 0 t < u 0 (1/2)) ∧ Peaks.Result ∧
    (∀ t : ℝ, 0 < t →
      HasDerivAt (fun s => log (u 0 s)) (-1/(2*t)+1/(4*t^2)) t ∧
      deriv (fun x => u x t) 0 = 0 ∧
      deriv (deriv (fun x => u x t)) 0 = deriv (u 0) t ∧
      (IsLocalMin (fun x => u x t) 0 ↔ 0 < deriv (u 0) t) ∧
      (0 < deriv (u 0) t ↔ t < 1/2) ∧
      (deriv (u 0) t = 0 ↔ t = 1/2) ∧
      (deriv (u 0) t < 0 ↔ 1/2 < t) ∧
      ratio t = exp (-1/(4*t))) ∧
    ratio 25 = exp (-1/100) ∧ 0.990 < ratio 25 ∧ ratio 25 < 0.9901 := by
  refine ⟨warmest, Peaks.result, ?_, approx⟩
  intro t ht
  exact ⟨logTime ht,(bend ht).1,(bend ht).2,(Peaks.valley ht).trans (warming ht).symm,
    warming ht,level ht,cooling ht,compare ht⟩

end Arche.Lessons.Astra.AnaSpreadHeatWave3.Lumps
