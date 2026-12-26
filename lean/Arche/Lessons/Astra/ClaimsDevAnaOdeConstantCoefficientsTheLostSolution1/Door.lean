import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

namespace Arche.Lessons.Astra.ClaimsDevAnaOdeConstantCoefficientsTheLostSolution1.Door

open Filter Real Set
open scoped Topology
noncomputable section

def Solves (c : ℝ) (y : ℝ → ℝ) : Prop :=
  y 0 = 0 ∧ deriv y 0 = 1 ∧ Differentiable ℝ y ∧
    ∀ t, HasDerivAt (deriv y) (-2*c*deriv y t - y t) t

def rate (c : ℝ) := √(c^2 - 1)
def door (c t : ℝ) :=
  exp (-c*t) * (exp (rate c*t) - exp (-rate c*t)) / (2*rate c)
def critical (t : ℝ) := t * exp (-t)

private lemma dex (a t : ℝ) :
    HasDerivAt (fun x : ℝ => exp (a*x)) (exp (a*t) * a) t := by
  simpa using ((hasDerivAt_id' t).const_mul a).exp

/-- Solve one first-order factor using its integrating factor. -/
private lemma exponential {v : ℝ → ℝ} (a : ℝ)
    (hv : ∀ t, HasDerivAt v (a * v t) t) (t : ℝ) :
    v t = v 0 * exp (a*t) := by
  have zero (s : ℝ) : HasDerivAt (fun x => v x * exp (-a*x)) 0 s := by
    convert (hv s).mul (dex (-a) s) using 1
    ring
  have e := is_const_of_deriv_eq_zero (fun s => (zero s).differentiableAt)
    (fun s => (zero s).deriv) t 0
  simp only [neg_mul,exp_neg,mul_zero,neg_zero,exp_zero,inv_one,mul_one] at e
  exact mul_inv_eq_iff_eq_mul.mp e

/-- Applying the factor with root -c-w first leaves a single exponential
of initial value one. This remains valid when w is zero. -/
private lemma factor {c w : ℝ} (hw : w^2 = c^2 - 1) (y : ℝ → ℝ) :
    Solves c y ↔ y 0 = 0 ∧
      ∀ t, HasDerivAt y (exp ((-c+w)*t) - (c+w)*y t) t := by
  constructor
  · rintro ⟨y0,v0,dy,dv⟩
    let v := fun t => deriv y t + (c+w)*y t
    have d (t : ℝ) : HasDerivAt v ((-c+w)*v t) t := by
      convert (dv t).add ((dy t).hasDerivAt.const_mul (c+w)) using 1
      unfold v
      linear_combination y t * hw
    refine ⟨y0,fun t => ?_⟩
    have e := exponential _ d t
    simp only [v,y0,v0,mul_zero,add_zero,one_mul] at e
    rw [← e,add_sub_cancel_right]
    exact (dy t).hasDerivAt
  · rintro ⟨y0,dy⟩
    have eq : deriv y = fun t => exp ((-c+w)*t) - (c+w)*y t :=
      funext fun t => (dy t).deriv
    refine ⟨y0,by simp [eq,y0],fun t => (dy t).differentiableAt,fun t => ?_⟩
    rw [eq]
    convert (dex (-c+w) t).sub ((dy t).const_mul (c+w)) using 1
    linear_combination y t * hw

private lemma unique {c w : ℝ} (hw : w^2 = c^2 - 1) {y z : ℝ → ℝ}
    (hy : Solves c y) (hz : Solves c z) : y = z := by
  obtain ⟨y0,dy⟩ := (factor hw y).mp hy
  obtain ⟨z0,dz⟩ := (factor hw z).mp hz
  have d (t : ℝ) : HasDerivAt (fun x => y x - z x) (-(c+w)*(y t - z t)) t := by
    convert (dy t).sub (dz t) using 1
    ring
  funext t
  exact sub_eq_zero.mp (by simpa [y0,z0] using exponential _ d t)

private lemma above {c : ℝ} (hc : 1 < c) : 0 < rate c :=
  Real.sqrt_pos.mpr (by nlinarith)

private lemma distinct {c : ℝ} (hc : 1 < c) (y : ℝ → ℝ) : Solves c y ↔ y = door c := by
  have hw : rate c ^ 2 = c^2 - 1 := Real.sq_sqrt (by nlinarith)
  have he : door c = fun t =>
      (exp ((-c+rate c)*t) - exp ((-c-rate c)*t)) / (2*rate c) := by
    funext t
    unfold door
    rw [mul_sub,← exp_add,← exp_add,add_mul,sub_mul,neg_mul (rate c)]
    ring_nf
  have sol : Solves c (door c) := by
    rw [factor hw,he]
    refine ⟨by simp,fun t => ?_⟩
    convert ((dex (-c+rate c) t).sub (dex (-c-rate c) t)).div_const (2*rate c) using 1
    have pos := above hc
    field_simp
    ring
  exact ⟨fun h => unique hw h sol, fun e => e.symm ▸ sol⟩

private lemma dc (t : ℝ) : HasDerivAt critical ((1-t)*exp (-t)) t := by
  unfold critical
  convert (hasDerivAt_id' t).mul (hasDerivAt_id' t).neg.exp using 1
  ring

private lemma repeated (y : ℝ → ℝ) : Solves 1 y ↔ y = critical := by
  have hw : (0 : ℝ)^2 = 1^2 - 1 := by norm_num
  have sol : Solves 1 critical := by
    rw [factor hw]
    refine ⟨by simp [critical],fun t => ?_⟩
    convert dc t using 1
    simp [critical]
    ring
  exact ⟨fun h => unique hw h sol, fun e => e.symm ▸ sol⟩

end
end Arche.Lessons.Astra.ClaimsDevAnaOdeConstantCoefficientsTheLostSolution1.Door
