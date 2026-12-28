import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaRatesPushBreathAndHammer1.Hammer

open Real Set
noncomputable section

def period (c ω : ℝ) := 2 * π / √(ω^2 - c^2)
def ratio (c ω : ℝ) := exp (-c * period c ω)

/-- Position and velocity have their one-sided limiting values at the two ends.
Only the open interval is subject to the differential equation. -/
def Free (c ω a T : ℝ) (x v : ℝ → ℝ) : Prop :=
  ContinuousOn x (Icc a (a+T)) ∧ ContinuousOn v (Icc a (a+T)) ∧
  ∀ t ∈ Ioo a (a+T), HasDerivAt x (v t) t ∧ HasDerivAt v (-2*c*v t - ω^2*x t) t

variable {c ω a T w : ℝ} {x v : ℝ → ℝ}

/-- The two rotating coordinates after removing the exponential decay. -/
private lemma conserved (seg : Free c ω a T x v) (hw : w^2 = ω^2 - c^2)
    (ht : 0 < T) (full : w*T = 2*π) (φ : ℝ) :
    (v (a+T) + c*x (a+T))*cos φ + w*x (a+T)*sin φ =
    exp (-c*T) * ((v a + c*x a)*cos φ + w*x a*sin φ) := by
  let F (t : ℝ) := exp (c*(t-a)) * ((v t + c*x t)*cos (w*(t-a)+φ) + w*x t*sin (w*(t-a)+φ))
  obtain ⟨cx,cv,ode⟩ := seg
  have cf : ContinuousOn F (Icc a (a+T)) := by unfold F; fun_prop
  have df (t : ℝ) (h : t ∈ Ioo a (a+T)) : HasDerivAt F 0 t := by
    obtain ⟨dx,dv⟩ := ode t h
    have d := (hasDerivAt_id' t).sub_const a
    have ang := (d.const_mul w).add_const φ
    convert ((d.const_mul c).exp.mul
      (((dv.add (dx.const_mul c)).mul ang.cos).add ((dx.const_mul w).mul ang.sin))) using 1
    simp only [Pi.add_apply,Pi.mul_apply]
    linear_combination -exp (c*(t-a)) * x t * cos (w*(t-a)+φ) * hw
  obtain ⟨_,_,e⟩ := exists_hasDerivAt_eq_slope F (fun _ => 0) (lt_add_of_pos_right a ht) cf df
  have eq := sub_eq_zero.mp ((div_eq_zero_iff.mp e.symm).resolve_right (by linarith))
  unfold F at eq
  rw [add_sub_cancel_left,full,add_comm (2*π),cos_add_two_pi,sin_add_two_pi] at eq
  simp only [sub_self,mul_zero,zero_add,exp_zero,one_mul] at eq
  rw [neg_mul,exp_neg,← eq, inv_mul_cancel_left₀ (exp_ne_zero _)]

lemma freq (hc : 0 < c) (hω : c < ω) : 0 < √(ω^2-c^2) := sqrt_pos.2 (by nlinarith)

lemma positive (hc : 0 < c) (hω : c < ω) : 0 < period c ω :=
  div_pos Real.two_pi_pos (freq hc hω)

lemma oneTurn (hc : 0 < c) (hω : c < ω) (seg : Free c ω a (period c ω) x v) :
    x (a+period c ω) = ratio c ω*x a ∧ v (a+period c ω) = ratio c ω*v a := by
  have hw := freq hc hω
  have h := conserved seg (sq_sqrt (show 0 ≤ ω^2-c^2 by nlinarith)) (positive hc hω)
    (mul_div_cancel₀ _ hw.ne')
  have p := h (π/2)
  have s := h 0
  rw [cos_pi_div_two,sin_pi_div_two,mul_zero,zero_add,mul_one,mul_zero,zero_add,mul_one] at p
  rw [cos_zero,sin_zero,mul_one,mul_zero,add_zero,mul_one,mul_zero,add_zero] at s
  unfold ratio
  have eq := mul_left_cancel₀ hw.ne' (p.trans (mul_left_comm _ _ _))
  exact ⟨eq,by rw [eq] at s; linarith⟩
