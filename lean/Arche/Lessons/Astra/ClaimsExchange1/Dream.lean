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
  simp only [Pi.pow_apply, Pi.neg_apply, term, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
  field_simp
  ring

lemma by_parts {k q : ℕ} (hq : q + 1 ≤ k) :
    ((k : ℝ) + 1) * (∫ x in (0 : ℝ)..1, term k (q + 1) x) =
      ((q : ℝ) + 1) * (∫ x in (0 : ℝ)..1, term k q x) := by
  have a : Continuous (fun x => ((k : ℝ) + 1) * term k (q + 1) x) := (continuous_const (y := (k : ℝ) + 1)).mul (continuous_term hq)
  have b : Continuous (fun x => ((q : ℝ) + 1) * term k q x) := (continuous_const (y := (q : ℝ) + 1)).mul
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

/-- The common cap follows by applying -y log y ≤ 1-y at y = e x. -/
lemma cap {x : ℝ} (hx : 0 ≤ x) : negMulLog x ≤ 1 / exp 1 := by
  have h := negMulLog_le_one_sub_self (mul_nonneg (exp_pos 1).le hx)
  rw [negMulLog_mul, show negMulLog (exp 1) = -exp 1 by simp [negMulLog]] at h
  rw [le_div_iff₀ (exp_pos _)]
  linarith

lemma expand {x : ℝ} (hx : 0 < x) :
    HasSum (fun k : ℕ => negMulLog x ^ k / k.factorial) (1 / x ^ x) := by
  rw [Real.rpow_def_of_pos hx, one_div, ← Real.exp_neg,
    show -(log x * x) = negMulLog x by unfold negMulLog; ring, Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp _

/-- Sum and integral may be exchanged using the summable caps e^(-k) / k!. -/
theorem series :
    HasSum (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ (k + 1))
      (∫ x in (0 : ℝ)..1, 1 / x ^ x) := by
  simp_rw [← contribution]
  refine intervalIntegral.hasSum_integral_of_dominated_convergence
    (F := fun (k : ℕ) (x : ℝ) => negMulLog x ^ k / k.factorial)
    (fun (k : ℕ) (_ : ℝ) => (1 / exp 1) ^ k / k.factorial) ?_ ?_ ?_ ?_ ?_
  · intro k
    exact ((continuous_negMulLog.pow k).div_const _).aestronglyMeasurable
  · intro k
    filter_upwards with x hx
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
    have hp := negMulLog_nonneg hx.1.le hx.2
    rw [Real.norm_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hp (cap hx.1.le) _) (by positivity)
  · exact ae_of_all _ fun _ _ => (NormedSpace.expSeries_div_hasSum_exp (1 / exp 1)).summable
  · exact intervalIntegrable_const
  · filter_upwards with x hx
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
    exact expand hx.1

/-- The sum starts with 1 / 1¹, indexed by k = 0. -/
theorem dream : (∫ x in (0 : ℝ)..1, 1 / x ^ x) =
    ∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ (k + 1) :=
  series.tsum_eq.symm

end Arche.Lessons.Astra.ClaimsExchange1.Dream
