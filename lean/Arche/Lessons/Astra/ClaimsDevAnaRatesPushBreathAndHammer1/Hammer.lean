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

lemma ratio_lt (hc : 0 < c) (hω : c < ω) : ratio c ω < 1 :=
  exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hc) (positive hc hω))

/-- The kth segment starts just after the kick at time kT and ends just before
the next kick. No continuation of the motion past the last kick is required. -/
def Kicks (c ω u : ℝ) (n : ℕ) (x v : ℕ → ℝ → ℝ) : Prop :=
  x 0 0 = 0 ∧ v 0 0 = 0 + u ∧
  ∀ k : ℕ, k+1 < n →
    Free c ω (k * period c ω) (period c ω) (x k) (v k) ∧
    x (k+1) ((k+1 : ℕ) * period c ω) = x k (k * period c ω + period c ω) ∧
    v (k+1) ((k+1 : ℕ) * period c ω) = v k (k * period c ω + period c ω) + u

private def speed (q u : ℝ) (k : ℕ) := u*(1-q^(k+1))/(1-q)

private lemma start {q : ℝ} (h : q < 1) (u : ℝ) : speed q u 0 = u := by
  simp only [speed, Nat.zero_add, pow_one]
  exact mul_div_cancel_right₀ _ (sub_ne_zero.mpr h.ne')

private lemma nextSpeed {q : ℝ} (h : q < 1) (u : ℝ) (k : ℕ) :
    speed q u (k+1) = q * speed q u k + u := by
  unfold speed
  have hn := sub_ne_zero.mpr h.ne'
  rw [pow_succ q (k+1)]
  field_simp
  ring

private lemma after (hc : 0 < c) (hω : c < ω) {n : ℕ} {u : ℝ} {x v : ℕ → ℝ → ℝ}
    (motion : Kicks c ω u n x v) (k : ℕ) (hk : k < n) :
    x k (k * period c ω) = 0 ∧ v k (k * period c ω) = speed (ratio c ω) u k := by
  obtain ⟨px,pv,steps⟩ := motion
  induction k with
  | zero => simp [start (ratio_lt hc hω),px,pv]
  | succ k ih =>
    obtain ⟨x₀,v₀⟩ := ih (by omega)
    obtain ⟨free,x₁,v₁⟩ := steps k hk
    obtain ⟨ex,ev⟩ := oneTurn hc hω free
    rw [x₁,v₁,ex,ev,x₀,v₀,mul_zero,nextSpeed (ratio_lt hc hω)]
    exact ⟨rfl,rfl⟩

private lemma swing (hc : 0 < c) (hω : c < ω) (a V : ℝ) :
    ∃ x v, Free c ω a (period c ω) x v ∧ x a = 0 ∧ v a = V := by
  let w := √(ω^2-c^2)
  have hw : w ≠ 0 := (freq hc hω).ne'
  have sqw : w^2 = ω^2-c^2 := sq_sqrt (by nlinarith)
  let y (t : ℝ) := V * exp (-c*(t-a))
  let x (t : ℝ) := y t * sin (w*(t-a)) / w
  let v (t : ℝ) := y t * cos (w*(t-a)) - c*x t
  refine ⟨x,v,⟨by unfold x y; fun_prop,by unfold v x y; fun_prop,?_⟩,
    by simp [x],by simp [v,x,y]⟩
  intro t _
  have d := (hasDerivAt_id' t).sub_const a
  have dy : HasDerivAt y (-c*y t) t := by
    convert ((d.const_mul (-c)).exp.const_mul V) using 1
    unfold y; ring
  have dx : HasDerivAt x (v t) t := by
    convert (dy.mul (d.const_mul w).sin).div_const w using 1
    simp only [v,x]
    field_simp
    ring
  refine ⟨dx,?_⟩
  convert (dy.mul (d.const_mul w).cos).sub (dx.const_mul c) using 1
  simp only [v,x]
  field_simp
  linear_combination y t * sin (w*(t-a)) * sqw

lemma possible (hc : 0 < c) (hω : c < ω) (u : ℝ) (n : ℕ) :
    ∃ x v, Kicks c ω u n x v := by
  choose x v sol using fun k : ℕ =>
    swing hc hω (k * period c ω) (speed (ratio c ω) u k)
  refine ⟨x,v,?_,?_,?_⟩
  · simpa using (sol 0).2.1
  · simpa [start (ratio_lt hc hω)] using (sol 0).2.2
  intro k _
  obtain ⟨ex,ev⟩ := oneTurn hc hω (sol k).1
  refine ⟨(sol k).1,?_,?_⟩
  · rw [(sol (k+1)).2.1,ex,(sol k).2.1,mul_zero]
  · rw [(sol (k+1)).2.2,ev,(sol k).2.2,nextSpeed (ratio_lt hc hω)]

theorem certificate (c ω : ℝ) (hc : 0 < c) (hω : c < ω) :
    (∀ x v : ℝ → ℝ, (∀ t, HasDerivAt x (v t) t ∧ HasDerivAt v (-2*c*v t - ω^2*x t) t) →
      ∀ t, x (t+period c ω) = ratio c ω*x t ∧ v (t+period c ω) = ratio c ω*v t) ∧
    ∀ (u : ℝ) (n : ℕ), 1 ≤ n → (∃ x v, Kicks c ω u n x v) ∧
      ∀ x v, Kicks c ω u n x v →
        x (n-1) ((n-1 : ℕ)*period c ω) = 0 ∧
        v (n-1) ((n-1 : ℕ)*period c ω) = u*(1-(ratio c ω)^n)/(1-ratio c ω) := by
  constructor
  · intro x v h t
    exact oneTurn hc hω ⟨fun s _ => (h s).1.continuousAt.continuousWithinAt,
      fun s _ => (h s).2.continuousAt.continuousWithinAt,fun s _ => h s⟩
  intro u n hn
  refine ⟨possible hc hω u n,?_⟩
  intro x v motion
  simpa only [speed,Nat.sub_add_cancel hn] using after hc hω motion (n-1) (by omega)

end
end Arche.Lessons.Astra.ClaimsDevAnaRatesPushBreathAndHammer1.Hammer
