import Mathlib

/-! The exchange inquiry, problem "A power of itself". -/

noncomputable section
namespace Arche.Lessons.Astra.ClaimsExchange1.Dream

open MeasureTheory Real

/-- The integrand in the logarithmic moments for the term of order k. -/
def term (k q : ℕ) (x : ℝ) : ℝ := x ^ k * (-log x) ^ q

/-- Only moments with q ≤ k occur. Writing them in terms of -x log x
keeps the endpoint at zero continuous throughout integration by parts. -/
lemma continuous_term {k q : ℕ} (hq : q ≤ k) : Continuous (term k q) := by
  have eq : term k q = fun x => x ^ (k - q) * negMulLog x ^ q := by
    ext x
    rw [term, show negMulLog x = x * (-log x) by unfold negMulLog; ring,
      mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hq]
  rw [eq]
  fun_prop

lemma primitive {k q : ℕ} {x : ℝ} (hx : 0 < x) :
    HasDerivAt (term (k + 1) (q + 1))
      (((k : ℝ) + 1) * term k (q + 1) x - ((q : ℝ) + 1) * term k q x) x := by
  have d := (hasDerivAt_pow (k + 1) x).mul (((hasDerivAt_log hx.ne').neg).pow (q + 1))
  refine d.congr_deriv ?_
  simp only [term, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
  field_simp
  ring

lemma by_parts {k q : ℕ} (hq : q + 1 ≤ k) :
    ((k : ℝ) + 1) * (∫ x in (0 : ℝ)..1, term k (q + 1) x) =
      ((q : ℝ) + 1) * (∫ x in (0 : ℝ)..1, term k q x) := by
  have a := (continuous_const (y := (k : ℝ) + 1)).mul (continuous_term hq)
  have b := (continuous_const (y := (q : ℝ) + 1)).mul
    (continuous_term (show q ≤ k by omega))
  have step := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (zero_le_one : (0 : ℝ) ≤ 1)
    (continuous_term (show q + 1 ≤ k + 1 by omega)).continuousOn
    (f' := fun x => ((k : ℝ) + 1) * term k (q + 1) x - ((q : ℝ) + 1) * term k q x)
    (fun _ hx => primitive hx.1) ((a.sub b).intervalIntegrable 0 1)
  rw [intervalIntegral.integral_sub (a.intervalIntegrable 0 1) (b.intervalIntegrable 0 1),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at step
  apply sub_eq_zero.mp
  exact step.trans (by simp [term])

lemma moment {k q : ℕ} (hq : q ≤ k) :
    (∫ x in (0 : ℝ)..1, term k q x) = q.factorial / ((k : ℝ) + 1) ^ (q + 1) := by
  induction q with
  | zero => simp [term, integral_pow]
  | succ q ih =>
    apply mul_left_cancel₀ (show (k : ℝ) + 1 ≠ 0 by positivity)
    rw [by_parts hq, ih (by omega), Nat.factorial_succ, pow_succ _ (q + 1)]
    push_cast
    field_simp

lemma contribution (k : ℕ) :
    (∫ x in (0 : ℝ)..1, negMulLog x ^ k / k.factorial) =
      1 / ((k : ℝ) + 1) ^ (k + 1) := by
  have eq (x : ℝ) : negMulLog x ^ k = term k k x := by
    rw [show negMulLog x = x * (-log x) by unfold negMulLog; ring, mul_pow, term]
  simp_rw [eq]
  rw [intervalIntegral.integral_div, moment (le_refl k)]
  have hp : (k.factorial : ℝ) ≠ 0 := by positivity
  field_simp
