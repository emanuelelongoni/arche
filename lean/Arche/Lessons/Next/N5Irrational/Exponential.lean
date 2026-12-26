import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Tactic

/-! Rational powers of `e` are irrational (`nt.irrational.exponential`). -/

namespace Arche.Lessons.Next.N5Irrational.Exponential
open Polynomial Filter Topology
open scoped Nat

/-! ### Step 2 -/

/-- The polynomial `f(x) = x^n (1-x)^n / n!`. -/
noncomputable def f (n : ℕ) : ℝ[X] := C (1 / (n ! : ℝ)) * (X ^ n * (1 - X) ^ n)

lemma f_eval (n : ℕ) (x : ℝ) : (f n).eval x = x ^ n * (1 - x) ^ n / n ! := by
  simp [f]; ring

/-- Step 2 at `0`: the derivatives of an order below `n` vanish, the others are an integer times
`j!/n!`. -/
lemma at_zero (n j : ℕ) : ∃ m : ℤ, (derivative^[j] (f n)).eval 0 = m := by
  have e : (derivative^[j] (f n)).eval 0 = 1 / (n ! : ℝ) * (j ! * (X ^ n * (1 - X) ^ n : ℝ[X]).coeff j) := by
    rw [f, iterate_derivative_C_mul, eval_mul, eval_C, ← coeff_zero_eq_eval_zero,
      coeff_iterate_derivative]
    simp [Nat.descFactorial_self]
  rw [e, coeff_X_pow_mul']
  split_ifs with h
  · obtain ⟨k, hk⟩ := Nat.factorial_dvd_factorial h
    have c : ((1 - X) ^ n : ℝ[X]).coeff (j - n) = (((1 - X) ^ n : ℤ[X]).coeff (j - n) : ℤ) := by
      have : ((1 - X) ^ n : ℝ[X]) = ((1 - X) ^ n : ℤ[X]).map (Int.castRingHom ℝ) := by simp
      rw [this, coeff_map]; rfl
    refine ⟨k * ((1 - X) ^ n : ℤ[X]).coeff (j - n), ?_⟩
    have := n.factorial_ne_zero
    rw [c, hk]; push_cast; field_simp
  · exact ⟨0, by simp⟩

/-- Step 2 at `1`, by `f(1-x) = f(x)`. -/
lemma at_one (n j : ℕ) : ∃ m : ℤ, (derivative^[j] (f n)).eval 1 = m := by
  have s : (f n).comp (1 - X) = f n := by simp [f, mul_comm]
  obtain ⟨m, hm⟩ := at_zero n j
  refine ⟨(-1) ^ j * m, ?_⟩
  conv_lhs => rw [← s, iterate_derivative_comp_one_sub_X]
  simp [hm, eval_comp]

/-- The degree of `f` is at most `2n`. -/
lemma high (n k : ℕ) (hk : 2 * n < k) : derivative^[k] (f n) = 0 := by
  refine iterate_derivative_eq_zero (lt_of_le_of_lt ?_ hk)
  rw [f, two_mul]
  refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le_of_le (natDegree_X_pow_le _) ?_)
  refine (natDegree_pow_le).trans ?_
  have : (1 - X : ℝ[X]).natDegree ≤ 1 := by compute_degree
  nlinarith

/-- On `[0,1]` the values of `f` lie between `0` and `1/n!`, and inside they are positive. -/
lemma f_le (n : ℕ) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    0 ≤ (f n).eval x ∧ (f n).eval x ≤ 1 / n ! := by
  rw [f_eval, ← mul_pow]
  have a : 0 ≤ x * (1 - x) := mul_nonneg h0 (by linarith)
  refine ⟨by positivity, ?_⟩
  gcongr
  exact pow_le_one₀ a (by nlinarith)

lemma f_pos (n : ℕ) {x : ℝ} (h0 : 0 < x) (h1 : x < 1) : 0 < (f n).eval x := by
  rw [f_eval]
  have : 0 < 1 - x := by linarith
  positivity

/-! ### Step 3 -/

/-- `F = s^{2n} f - s^{2n-1} f' + ⋯ + f^{(2n)}`. -/
noncomputable def F (n s : ℕ) : ℝ[X] :=
  ∑ i ∈ Finset.range (2 * n + 1), C ((-1) ^ i * (s : ℝ) ^ (2 * n - i)) * derivative^[i] (f n)

/-- In `F' + sF` all members cancel except `s^{2n+1} f`. -/
lemma cancel (n s : ℕ) : derivative (F n s) + C (s : ℝ) * F n s = C ((s : ℝ) ^ (2 * n + 1)) * f n := by
  have h (k : ℕ) (hk : k ≤ 2 * n + 1) :
      derivative (∑ i ∈ Finset.range k, C ((-1) ^ i * (s : ℝ) ^ (2 * n - i)) * derivative^[i] (f n)) +
        C (s : ℝ) * ∑ i ∈ Finset.range k, C ((-1) ^ i * (s : ℝ) ^ (2 * n - i)) * derivative^[i] (f n) =
      C ((s : ℝ) ^ (2 * n + 1)) * f n -
        C ((-1) ^ k * (s : ℝ) ^ (2 * n + 1 - k)) * derivative^[k] (f n) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have i := ih (by omega)
      rw [Finset.sum_range_succ, derivative_add, derivative_C_mul, ← Function.iterate_succ_apply' derivative]
      have e : (s : ℝ) ^ (2 * n + 1 - k) = s * s ^ (2 * n - k) := by
        rw [← pow_succ']; congr 1; omega
      rw [e] at i
      rw [show 2 * n + 1 - (k + 1) = 2 * n - k by omega]
      simp only [map_mul, map_pow, map_neg, map_one] at i ⊢
      linear_combination i
  have := h (2 * n + 1) le_rfl
  rwa [high n _ (by omega), mul_zero, sub_zero] at this

/-- Step 3: `s^{2n+1} ∫ f e^{sx} = F(1) e^s - F(0)`. -/
lemma integral (n s : ℕ) :
    (s : ℝ) ^ (2 * n + 1) * ∫ x in (0 : ℝ)..1, (f n).eval x * Real.exp (s * x) =
      (F n s).eval 1 * Real.exp s - (F n s).eval 0 := by
  rw [← intervalIntegral.integral_const_mul]
  have d (x : ℝ) : HasDerivAt (fun x => (F n s).eval x * Real.exp (s * x))
      ((s : ℝ) ^ (2 * n + 1) * ((f n).eval x * Real.exp (s * x))) x := by
    have e := ((hasDerivAt_id x).const_mul (s : ℝ)).exp
    refine (((F n s).hasDerivAt x).mul e).congr_deriv ?_
    have := congrArg (eval x) (cancel n s)
    simp only [eval_add, eval_mul, eval_C] at this
    simp only [id]
    linear_combination Real.exp (s * x) * this
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => d x)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp

/-- The values of `F` at the ends are integers. -/
lemma values (n s : ℕ) : (∃ m : ℤ, (F n s).eval 0 = m) ∧ ∃ m : ℤ, (F n s).eval 1 = m := by
  choose u hu using at_zero n
  choose v hv using at_one n
  refine ⟨⟨∑ i ∈ Finset.range (2 * n + 1), (-1) ^ i * (s : ℤ) ^ (2 * n - i) * u i, ?_⟩,
    ⟨∑ i ∈ Finset.range (2 * n + 1), (-1) ^ i * (s : ℤ) ^ (2 * n - i) * v i, ?_⟩⟩
  · rw [F, eval_finsetSum]; push_cast
    exact Finset.sum_congr rfl fun i _ => by rw [eval_mul, eval_C, hu]
  · rw [F, eval_finsetSum]; push_cast
    exact Finset.sum_congr rfl fun i _ => by rw [eval_mul, eval_C, hv]

/-! ### Step 4 -/

/-- The integral is positive and at most `e^s/n!`. -/
lemma size (n s : ℕ) : 0 < ∫ x in (0 : ℝ)..1, (f n).eval x * Real.exp (s * x) ∧
    ∫ x in (0 : ℝ)..1, (f n).eval x * Real.exp (s * x) ≤ Real.exp s / n ! := by
  have c : Continuous fun x : ℝ => (f n).eval x * Real.exp (s * x) := by fun_prop
  refine ⟨intervalIntegral.intervalIntegral_pos_of_pos_on (c.intervalIntegrable _ _)
    (fun x hx => mul_pos (f_pos n hx.1 hx.2) (Real.exp_pos _)) one_pos, ?_⟩
  have := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (g := fun _ => Real.exp s / n !) zero_le_one
    (c.intervalIntegrable 0 1) (continuous_const.intervalIntegrable 0 1) fun x hx => by
      calc (f n).eval x * Real.exp (s * x) ≤ 1 / n ! * Real.exp s := by
            refine mul_le_mul (f_le n hx.1 hx.2).2 (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity)
            exact mul_le_of_le_one_right (Nat.cast_nonneg s) hx.2
        _ = _ := by ring
  simpa using this

/-- Step 4: `e^s` is irrational for every integer `s ≥ 1`. -/
lemma natural (s : ℕ) (hs : 1 ≤ s) : Irrational (Real.exp s) := by
  rintro ⟨r, hr⟩
  have q0 : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
  have s0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hq : (r.den : ℝ) * Real.exp s = r.num := by
    rw [← hr]; exact_mod_cast Rat.den_mul_eq_num r
  -- the bound tends to `0`
  have lim : Tendsto (fun n : ℕ => r.den * (s * Real.exp s) * (((s : ℝ) ^ 2) ^ n / n !)) atTop (𝓝 0) := by
    simpa using (FloorSemiring.tendsto_pow_div_factorial_atTop ((s : ℝ) ^ 2)).const_mul
      (r.den * (s * Real.exp s))
  obtain ⟨n, hn⟩ := (lim.eventually_lt_const one_pos).exists
  obtain ⟨⟨u, hu⟩, v, hv⟩ := values n s
  have key := integral n s
  obtain ⟨p, b⟩ := size n s
  -- `q (F(1) e^s - F(0))` is an integer between `0` and `1`
  have int : (r.den : ℝ) * ((F n s).eval 1 * Real.exp s - (F n s).eval 0) = (v * r.num - r.den * u : ℤ) := by
    rw [hu, hv]; push_cast; rw [← hq]; ring
  have low : (0 : ℝ) < (v * r.num - r.den * u : ℤ) := by
    rw [← int, ← key]; positivity
  have up : ((v * r.num - r.den * u : ℤ) : ℝ) < 1 := by
    rw [← int, ← key]
    refine lt_of_le_of_lt ?_ hn
    calc _ ≤ (r.den : ℝ) * ((s : ℝ) ^ (2 * n + 1) * (Real.exp s / n !)) := by gcongr
      _ = _ := by rw [pow_succ, pow_mul]; ring
  have a : 0 < v * r.num - r.den * u := by exact_mod_cast low
  have b : v * r.num - r.den * u < 1 := by exact_mod_cast up
  omega

/-! ### Steps 1 and 5 -/

/-- Step 1: it is enough to treat positive integers. -/
lemma rational (r : ℚ) (hr : r ≠ 0) : Irrational (Real.exp r) := by
  -- `e^r` to the power `t` is `e^s`
  have e : Real.exp r ^ r.den = Real.exp r.num := by
    rw [← Real.exp_natCast_mul]
    congr 1; exact_mod_cast Rat.den_mul_eq_num r
  refine Irrational.of_pow r.den ?_
  rw [e]
  have n0 : r.num ≠ 0 := Rat.num_ne_zero.mpr hr
  obtain ⟨s, h | h⟩ := r.num.eq_nat_or_neg
  · rw [h]; exact_mod_cast natural s (by omega)
  · rw [h]; push_cast
    rw [Real.exp_neg, irrational_inv_iff]
    exact natural s (by omega)

/-- `nt.irrational.exponential`, by the proof `nt.irrational.exponential.proof`. -/
theorem exponential :
    (∀ r : ℚ, r ≠ 0 → Irrational (Real.exp r)) ∧
    ∀ r : ℚ, 0 < r → r ≠ 1 → Irrational (Real.log r) := by
  refine ⟨rational, fun r h0 h1 => ?_⟩
  -- Step 5
  rintro ⟨q, hq⟩
  have r0 : (0 : ℝ) < r := by exact_mod_cast h0
  have q0 : q ≠ 0 := by
    rintro rfl
    have : Real.log r = 0 := by rw [← hq]; simp
    exact h1 (by exact_mod_cast Real.eq_one_of_pos_of_log_eq_zero r0 this)
  have := rational q q0
  rw [hq, Real.exp_log r0] at this
  exact this ⟨r, rfl⟩

end Arche.Lessons.Next.N5Irrational.Exponential
