import Mathlib

namespace Arche.Lessons.LinearOde.Damped
open Real Set
noncomputable section

def Sol (c : ℝ) (y v : ℝ → ℝ) := ∀ t, HasDerivAt y (v t) t ∧
  HasDerivAt v (-2*c*v t - y t) t

private lemma fixed (f : ℝ → ℝ) (h : ∀ t, HasDerivAt f 0 t) (t : ℝ) :
    f t = f 0 := is_const_of_deriv_eq_zero (fun x => (h x).differentiableAt)
      (fun x => (h x).deriv) t 0

-- Shift both characteristic roots by c.
private lemma shift {c : ℝ} {y v : ℝ → ℝ} (h : Sol c y v) :
    ∃ u w : ℝ → ℝ, (∀ t, u t = exp (c*t)*y t) ∧ w 0 = v 0 + c*y 0 ∧
      ∀ t, HasDerivAt u (w t) t ∧ HasDerivAt w ((c^2-1)*u t) t := by
  refine ⟨fun t => exp (c*t)*y t, fun t => exp (c*t)*(v t+c*y t),
    fun _ => rfl, by simp, ?_⟩
  intro t
  have e := ((hasDerivAt_id' t).const_mul c).exp
  constructor
  · convert e.mul (h t).1 using 1
    ring
  · convert e.mul ((h t).2.add ((h t).1.const_mul c)) using 1
    simp only [Pi.add_apply]
    ring

private lemma repeated {y v : ℝ → ℝ} (h : Sol 1 y v) (t : ℝ) :
    exp t * y t = y 0 + (v 0 + y 0)*t := by
  obtain ⟨u,w,e,i,d⟩ := shift h
  have hw := fixed w (fun s => by simpa using (d s).2)
  have line := fixed (fun s => u s - w 0*s) (fun s => by
    convert (d s).1.sub ((hasDerivAt_id' s).const_mul (w 0)) using 1
    rw [hw s]; ring) t
  simp [e,i] at line
  linarith

/-- x.ana.ode.damped.solution, step 1. The repeated root and the initial data. -/
theorem critical :
    (Sol 1 (fun t => (1+t)*exp (-t)) (fun t => -t*exp (-t))) ∧
    ((1+(0:ℝ))*exp (-0) = 1 ∧ -(0:ℝ)*exp (-0) = 0) ∧
    ∀ y v, Sol 1 y v → y 0 = 1 → v 0 = 0 → ∀ t, y t = (1+t)*exp (-t) := by
  refine ⟨?_, by simp, ?_⟩
  · intro t
    have d := hasDerivAt_id' t
    constructor
    · convert (d.const_add 1).mul d.neg.exp using 1
      simp only [Pi.neg_apply]
      ring
    · convert d.neg.mul d.neg.exp using 1
      simp only [Pi.neg_apply]
      ring
  intro y v h a b t
  have l := repeated h t
  rw [a,b] at l
  rw [exp_neg, ← div_eq_mul_inv, eq_div_iff (exp_pos t).ne']
  linarith

private lemma waves (u w : ℝ → ℝ) (r : ℝ) (hr : 0 < r)
    (d : ∀ t, HasDerivAt u (w t) t ∧ HasDerivAt w (-r^2*u t) t) (t : ℝ) :
    u t = u 0*cos (r*t) + w 0/r*sin (r*t) := by
  have ds (s : ℝ) := (hasDerivAt_id' s).const_mul r
  have a := fixed (fun s => r*u s*cos (r*s) - w s*sin (r*s)) (fun s => by
    convert (((d s).1.const_mul r).mul (ds s).cos).sub
      ((d s).2.mul (ds s).sin) using 1
    ring) t
  have b := fixed (fun s => r*u s*sin (r*s) + w s*cos (r*s)) (fun s => by
    convert (((d s).1.const_mul r).mul (ds s).sin).add
      ((d s).2.mul (ds s).cos) using 1
    ring) t
  simp at a b
  field_simp
  linear_combination cos (r*t)*a + sin (r*t)*b - r*u t*(sin_sq_add_cos_sq (r*t))

private lemma oscillates (A B r : ℝ) (hr : 0 < r) :
    {t : ℝ | A*cos (r*t) + B*sin (r*t) = 0}.Infinite := by
  let z : ℂ := ⟨A,B⟩
  by_cases h : z = 0
  · have a : A = 0 := congrArg Complex.re h
    have b : B = 0 := congrArg Complex.im h
    simp [a,b]
    exact infinite_univ
  have phase (x : ℝ) : A*cos x + B*sin x = ‖z‖ * cos (x-z.arg) := by
    rw [cos_sub, Complex.cos_arg h, Complex.sin_arg]
    have hn := norm_ne_zero_iff.mpr h
    change _ = ‖z‖ * (cos x * (A / ‖z‖) + sin x * (B / ‖z‖))
    field_simp
  apply infinite_of_not_bddAbove
  rw [not_bddAbove_iff]
  intro x
  obtain ⟨n,hn⟩ := exists_nat_gt ((x*r-z.arg-π/2)/(2*π))
  have lt := (div_lt_iff₀ (by positivity : 0 < 2*π)).mp hn
  refine ⟨(z.arg+π/2+n*(2*π))/r, ?_, (lt_div_iff₀ hr).mpr (by linarith)⟩
  change A * _ + B * _ = 0
  rw [phase, mul_div_cancel₀ _ hr.ne', show z.arg+π/2+n*(2*π)-z.arg =
    π/2+n*(2*π) by ring, cos_add_nat_mul_two_pi, cos_pi_div_two, mul_zero]

private lemma realRoots (u w : ℝ → ℝ) (r : ℝ) (_hr : 0 < r)
    (d : ∀ t, HasDerivAt u (w t) t ∧ HasDerivAt w (r^2*u t) t) (t : ℝ) :
    2*r*u t = (r*u 0+w 0)*exp (r*t) + (r*u 0-w 0)*exp (-(r*t)) := by
  have ds (s : ℝ) := (hasDerivAt_id' s).const_mul r
  have a := fixed (fun s => (r*u s+w s)*exp (-(r*s))) (fun s => by
    convert (((d s).1.const_mul r).add (d s).2).mul (ds s).neg.exp using 1
    simp only [Pi.add_apply, Pi.neg_apply]
    ring) t
  have b := fixed (fun s => (r*u s-w s)*exp (r*s)) (fun s => by
    convert (((d s).1.const_mul r).sub (d s).2).mul (ds s).exp using 1
    simp only [Pi.sub_apply]
    ring) t
  simp [exp_neg, ← div_eq_mul_inv] at a b
  rw [div_eq_iff (exp_pos _).ne'] at a
  rw [exp_neg, ← div_eq_mul_inv, ← b, mul_div_cancel_right₀ _ (exp_pos _).ne']
  linarith

/-- x.ana.ode.damped.solution, step 2. Classification by the shifted roots. -/
theorem classification {c : ℝ} (hc : 0 < c) (y v : ℝ → ℝ) (h : Sol c y v)
    (nonzero : ∃ t, y t ≠ 0) : {t | y t = 0}.Infinite ↔ c < 1 := by
  obtain ⟨u,w,e,_,d⟩ := shift h
  have zero (t) : u t = 0 ↔ y t = 0 := by simp [e, (exp_pos _).ne']
  rcases lt_trichotomy c 1 with l|l|l
  · let r := √(1-c^2)
    have p : 0 < 1-c^2 := by nlinarith
    have hr := sqrt_pos.mpr p
    have sq : -r^2 = c^2-1 := by unfold r; rw [sq_sqrt p.le]; ring
    have form := waves u w r hr (by rw [sq]; exact d)
    refine iff_of_true ((oscillates (u 0) (w 0/r) r hr).mono ?_) l
    intro t ht
    exact (zero t).mp ((form t).trans ht)
  · subst c
    simp only [lt_self_iff_false, iff_false]
    apply Set.Finite.not_infinite; apply Set.Subsingleton.finite
    intro s hs t ht
    change y s = 0 at hs
    change y t = 0 at ht
    have a := repeated h s
    have b := repeated h t
    rw [hs,mul_zero] at a
    rw [ht,mul_zero] at b
    have eq : (v 0+y 0)*(s-t) = 0 := by linarith
    rcases mul_eq_zero.mp eq with k|k
    · obtain ⟨x,hx⟩ := nonzero
      have g := repeated h x
      rw [k] at g a
      exact False.elim (mul_ne_zero (exp_pos x).ne' hx (by linarith))
    exact sub_eq_zero.mp k
  rw [iff_false_intro (not_lt.mpr l.le), iff_false]
  let r := √(c^2-1)
  have p : 0 < c^2-1 := by nlinarith
  have hr : 0 < r := sqrt_pos.mpr p
  have sq : r^2 = c^2-1 := sq_sqrt p.le
  have form := realRoots u w r hr (by rw [sq]; exact d)
  let A := r*u 0+w 0
  let B := r*u 0-w 0
  have root (s) (hs : y s = 0) : A*exp (2*r*s) + B = 0 := by
    have g := form s
    rw [(zero s).mpr hs,mul_zero,exp_neg,← div_eq_mul_inv] at g
    rw [show 2*r*s = r*s+r*s by ring, exp_add]
    unfold A B
    have k := (eq_div_iff (exp_pos (r*s)).ne').mp
      (show -((r*u 0+w 0)*exp (r*s)) = (r*u 0-w 0)/exp (r*s) by linarith)
    linarith
  apply Set.Finite.not_infinite; apply Set.Subsingleton.finite
  intro s hs t ht
  have a := root s hs
  have b := root t ht
  have ne : A ≠ 0 := by
    intro k
    have kb : B = 0 := by rw [k] at a; linarith
    obtain ⟨x,hx⟩ := nonzero
    have g := form x
    change 2*r*u x = A*_ + B*_ at g
    rw [k,kb] at g
    exact mul_ne_zero (by positivity : 2*r ≠ 0) (mt (zero x).mp hx) (by linarith)
  exact mul_left_cancel₀ (by positivity : 2*r ≠ 0)
    (exp_injective (mul_left_cancel₀ ne (by linarith : A*exp (2*r*s) = A*exp (2*r*t))))

/-- x.ana.ode.damped.solution. The initial-value problem and zero classification. -/
theorem damped : (
    (Sol 1 (fun t => (1+t)*exp (-t)) (fun t => -t*exp (-t))) ∧
    ((1+(0:ℝ))*exp (-0) = 1 ∧ -(0:ℝ)*exp (-0) = 0) ∧
    ∀ y v, Sol 1 y v → y 0 = 1 → v 0 = 0 → ∀ t, y t = (1+t)*exp (-t)) ∧
    (∀ c : ℝ, 0 < c → ∀ y v, Sol c y v → (∃ t, y t ≠ 0) →
      ({t | y t = 0}.Infinite ↔ c < 1)) :=
  ⟨critical, fun _ hc => classification hc⟩
end
end Arche.Lessons.LinearOde.Damped
