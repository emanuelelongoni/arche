import Arche.Lessons.Astra.GeoPackingOTouchingBalls1.Shared

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Astra.GeoPackingOTouchingBalls1.Laplace

open Arche.Lessons.Approximation.Legendre
open MeasureTheory Real Set

private def u (t : ℝ) (b : ℂ) (x : ℝ) : ℂ := t + b * cos x

/-- Differentiate the auxiliary function with zero endpoint values. -/
private lemma recurrenceDeriv (t : ℝ) (b : ℂ) (hb : b^2 = (t:ℂ)^2-1)
    (n : ℕ) (x : ℝ) :
    HasDerivAt (fun x : ℝ => b * u t b x ^ (n+1) * sin x)
      (((n:ℂ)+2)*u t b x^(n+2) - (2*((n:ℂ)+1)+1)*t*u t b x^(n+1)
        + ((n:ℂ)+1)*u t b x^n) x := by
  have du : HasDerivAt (u t b) (b * (↑(-sin x) : ℂ)) x :=
    ((hasDerivAt_cos x).ofReal_comp.const_mul b).const_add (t:ℂ)
  have trig : (sin x : ℂ)^2 + (cos x : ℂ)^2 = 1 := by
    exact_mod_cast sin_sq_add_cos_sq x
  have alg : -(b^2) * (sin x : ℂ)^2 = u t b x ^ 2 - 2*t*u t b x + 1 := by
    unfold u
    linear_combination -(b^2) * trig - hb
  have h := ((du.pow (n+1)).const_mul b).mul (hasDerivAt_sin x).ofReal_comp
  refine h.congr_deriv ?_
  simp only [Pi.pow_apply, Nat.cast_add, Nat.cast_one, Complex.ofReal_neg, Nat.add_sub_cancel]
  rw [pow_succ _ (n+1), pow_succ _ n]
  have bc : b * cos x = u t b x - t := by unfold u; ring
  linear_combination ((n:ℂ)+1)*u t b x^n * alg + u t b x^n * u t b x * bc

private lemma recurrenceInt (t : ℝ) (b : ℂ) (hb : b^2 = (t:ℂ)^2-1)
    (n : ℕ) :
    ((n:ℂ)+2)*(∫ x in (0:ℝ)..π, u t b x^(n+2)) -
    (2*((n:ℂ)+1)+1)*t*(∫ x in (0:ℝ)..π, u t b x^(n+1)) +
    ((n:ℂ)+1)*(∫ x in (0:ℝ)..π, u t b x^n) = 0 := by
  have hu : Continuous (u t b) := by unfold u; fun_prop
  have int (m : ℕ) (a : ℂ) : IntervalIntegrable (fun x => a * u t b x^m) volume 0 π :=
    (continuous_const.mul (hu.pow m)).intervalIntegrable _ _
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub (int _ _) (int _ _),
    ← intervalIntegral.integral_add ((int _ _).sub (int _ _)) (int _ _),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => recurrenceDeriv t b hb n x)
      (((int _ _).sub (int _ _)).add (int _ _))]
  simp

/-- Identify the unnormalized integral by the Legendre recurrence. -/
private lemma formula (t : ℝ) (b : ℂ) (hb : b^2 = (t:ℂ)^2-1) (k : ℕ) :
    (∫ x in (0:ℝ)..π, u t b x^k) = (π:ℂ) * (P k).eval t := by
  induction k using Nat.twoStepInduction with
  | zero => simp [Shared.p0,intervalIntegral.integral_const]
  | one =>
    have hd (x : ℝ) : HasDerivAt (fun x : ℝ => (t:ℂ)*x+b*sin x) (u t b x) x := by
      simpa only [u, Complex.ofReal_one, mul_one, Pi.add_apply] using! (((hasDerivAt_id' x).ofReal_comp.const_mul (t:ℂ)).add
        ((hasDerivAt_sin x).ofReal_comp.const_mul b))
    have hu : Continuous (u t b) := by unfold u; fun_prop
    simp only [pow_one]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      (hu.intervalIntegrable _ _), Shared.p1]
    simp [mul_comm]
  | more n h0 h1 =>
    have h := recurrenceInt t b hb n
    rw [h0, h1] at h
    have e := congrArg Complex.ofReal (Shared.step (n+1) (by omega) t)
    simp only [Nat.add_sub_cancel, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub,
      Complex.ofReal_natCast, Complex.ofReal_one, Complex.ofReal_ofNat, Nat.cast_add, Nat.cast_one] at e
    have ne : (n:ℂ)+2 ≠ 0 := by exact_mod_cast (show n+2 ≠ 0 by omega)
    apply mul_left_cancel₀ ne
    linear_combination h - (π:ℂ) * e

private def envelope (k : ℕ) (s x : ℝ) := exp (-(k:ℝ)/2 * s^2 * sin x ^ 2)

private lemma pointwise (t s : ℝ) (hs : s^2 = 1-t^2) (k : ℕ) (x : ℝ) :
    ‖u t (s * Complex.I) x ^ k‖ ≤ envelope k s x := by
  let z := u t (s * Complex.I) x
  have e : ‖z‖^2 = 1 - s^2 * sin x ^ 2 := by
    have d := Complex.sq_norm_sub_sq_re z
    have hr : z.re = t := by simp [z,u]
    have hi : z.im = s * cos x := by simp [z,u,-Complex.ofReal_cos]
    rw [hr,hi] at d
    linear_combination d + hs + s^2 * sin_sq_add_cos_sq x
  have h : ‖z‖^2 ≤ exp (-(s^2 * sin x ^ 2)) := by
    rw [e, sub_eq_neg_add]
    exact add_one_le_exp _
  change ‖z ^ k‖ ≤ _
  unfold envelope
  rw [← sq_le_sq₀ (norm_nonneg _) (exp_pos _).le, norm_pow,
    ← pow_mul, Nat.mul_comm k, pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) h k).trans_eq ?_
  rw [← Real.exp_natCast_mul, sq (exp _), ← exp_add]
  congr 1
  ring

private lemma half (k : ℕ) (s : ℝ) :
    (∫ x in (0:ℝ)..π, envelope k s x) = 2 * ∫ x in (0:ℝ)..π/2, envelope k s x := by
  have cont : Continuous (envelope k s) := by unfold envelope; fun_prop
  have sym := intervalIntegral.integral_comp_sub_left (a := 0) (b := π/2) (envelope k s) π
  rw [show π - π/2 = π/2 by ring, sub_zero] at sym
  simp only [envelope,sin_pi_sub] at sym
  rw [← intervalIntegral.integral_add_adjacent_intervals (cont.intervalIntegrable 0 (π/2))
    (cont.intervalIntegrable (π/2) π), two_mul]
  exact congrArg (fun z => (∫ x in (0:ℝ)..π/2, envelope k s x) + z) sym.symm

private lemma gaussian (k : ℕ) (hk : 0 < (k : ℝ)) (s : ℝ) (hs : 0 < s) :
    (∫ x in (0:ℝ)..π, envelope k s x) ≤ π * (1/s * √(π/(2*k))) := by
  let b := 2*k*s^2/π^2
  have hb : 0 < b := by unfold b; positivity
  have cont : Continuous (envelope k s) := by unfold envelope; fun_prop
  have h : (∫ x in (0:ℝ)..π/2, envelope k s x) ≤ √(π/b)/2 := by
    calc
      _ ≤ ∫ x in (0:ℝ)..π/2, exp (-b * x^2) := by
        apply intervalIntegral.integral_mono_on pi_div_two_pos.le
          (cont.intervalIntegrable _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)
        intro x hx
        have hsq := pow_le_pow_left₀ (by have := hx.1; positivity)
          (Real.mul_le_sin hx.1 hx.2) 2
        unfold envelope b
        apply exp_le_exp.mpr
        linear_combination ((k:ℝ)/2*s^2) * hsq
      _ ≤ ∫ x in Ioi (0 : ℝ), exp (-b * x^2) := by
        rw [intervalIntegral.integral_of_le pi_div_two_pos.le]
        exact setIntegral_mono_set (integrable_exp_neg_mul_sq hb).integrableOn
          (Filter.Eventually.of_forall fun x => (exp_pos _).le) Ioc_subset_Ioi_self.eventuallySubset
      _ = _ := integral_gaussian_Ioi b
  rw [half]
  have e : √(π/b) = π * (1/s * √(π/(2*k))) := by
    rw [← sq_eq_sq₀ (by positivity) (by positivity), sq_sqrt (by positivity),
      mul_pow, mul_pow, sq_sqrt (by positivity)]
    unfold b
    field_simp
  linarith

/-- Step 2 of the three-dimensional Delsarte bound. -/
lemma bound (k : ℕ) (hk : 1 ≤ k) (t : ℝ) (hl : -1 < t) (hr : t < 1) :
    |(P k).eval t| ≤ 1 / Real.sqrt (1-t^2) * Real.sqrt (Real.pi / (2*k)) := by
  let s := √(1-t^2)
  have he : 0 < 1-t^2 := by nlinarith
  have hs : s^2 = 1-t^2 := sq_sqrt he.le
  let b : ℂ := s * Complex.I
  have hb : b^2 = (t:ℂ)^2 - 1 := by
    unfold b
    rw [mul_pow, Complex.I_sq]
    have h : (s:ℂ)^2 = 1 - (t:ℂ)^2 := by exact_mod_cast hs
    rw [h]; ring
  have hc : Continuous (fun x => ‖u t b x ^ k‖) := by unfold u; fun_prop
  have hd : Continuous (envelope k s) := by unfold envelope; fun_prop
  apply le_of_mul_le_mul_left _ pi_pos
  calc
    π * |(P k).eval t| = ‖∫ x in (0:ℝ)..π, u t b x^k‖ := by
      rw [formula t b hb, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos pi_pos]
    _ ≤ ∫ x in (0:ℝ)..π, ‖u t b x ^ k‖ := intervalIntegral.norm_integral_le_integral_norm pi_pos.le
    _ ≤ ∫ x in (0:ℝ)..π, envelope k s x :=
      intervalIntegral.integral_mono_on pi_pos.le (hc.intervalIntegrable _ _)
        (hd.intervalIntegrable _ _) (fun x _ => pointwise t s hs k x)
    _ ≤ _ := gaussian k (by exact_mod_cast hk) s (sqrt_pos_of_pos he)

end Arche.Lessons.Astra.GeoPackingOTouchingBalls1.Laplace
