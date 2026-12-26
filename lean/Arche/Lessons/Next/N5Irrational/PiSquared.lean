import Mathlib.NumberTheory.ZetaValues
import Arche.Lessons.Next.N5Irrational.Exponential

/-! The square of `π` is irrational (`nt.irrational.pi-squared`). The polynomial
`f = x^n (1-x)^n / n!` and the integrality of its derivatives at the ends come from the proof for
the powers of `e`. -/

namespace Arche.Lessons.Next.N5Irrational.PiSquared
open Polynomial Filter Topology Real
open Arche.Lessons.Next.N5Irrational.Exponential (f high f_le f_pos at_zero at_one)
open scoped Nat

/-- `F = b^n (π^{2n} f - π^{2n-2} f'' + ⋯ + (-1)^n f^{(2n)})`. -/
noncomputable def F (n b : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.range (n + 1), C ((-1) ^ j * ((b : ℝ) ^ n * (π ^ 2) ^ (n - j))) * derivative^[2 * j] (f n)

/-- Step 1: in `F'' + π² F` all members cancel except the first. -/
lemma cancel (n a b : ℕ) (h : (b : ℝ) * π ^ 2 = a) :
    derivative (derivative (F n b)) + C (π ^ 2) * F n b = C (π ^ 2 * (a : ℝ) ^ n) * f n := by
  have t (k : ℕ) (hk : k ≤ n + 1) :
      derivative (derivative (∑ j ∈ Finset.range k,
          C ((-1) ^ j * ((b : ℝ) ^ n * (π ^ 2) ^ (n - j))) * derivative^[2 * j] (f n))) +
        C (π ^ 2) * ∑ j ∈ Finset.range k,
          C ((-1) ^ j * ((b : ℝ) ^ n * (π ^ 2) ^ (n - j))) * derivative^[2 * j] (f n) =
      C ((b : ℝ) ^ n * (π ^ 2) ^ (n + 1)) * f n -
        C ((-1) ^ k * ((b : ℝ) ^ n * (π ^ 2) ^ (n + 1 - k))) * derivative^[2 * k] (f n) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have i := ih (by omega)
      have e : (π ^ 2) ^ (n + 1 - k) = π ^ 2 * (π ^ 2) ^ (n - k) := by
        rw [← pow_succ']; congr 1; omega
      rw [e] at i
      rw [Finset.sum_range_succ, derivative_add, derivative_add, derivative_C_mul, derivative_C_mul,
        ← Function.iterate_succ_apply' derivative, ← Function.iterate_succ_apply' derivative,
        show (2 * k).succ.succ = 2 * (k + 1) by omega, show n + 1 - (k + 1) = n - k by omega]
      generalize (π ^ 2) ^ (n - k) = y at *
      generalize (π ^ 2) ^ (n + 1) = z at *
      simp only [map_mul, map_pow, map_neg, map_one] at i ⊢
      linear_combination i
  have := t (n + 1) le_rfl
  rw [high n _ (by omega), mul_zero, sub_zero] at this
  rw [F, this, ← h]
  congr 2; rw [mul_pow]; ring

/-- Step 1: `F(0)` and `F(1)` are integers. -/
lemma values (n a b : ℕ) (h : (b : ℝ) * π ^ 2 = a) :
    (∃ m : ℤ, (F n b).eval 0 = m) ∧ ∃ m : ℤ, (F n b).eval 1 = m := by
  have co (j : ℕ) (hj : j ∈ Finset.range (n + 1)) :
      (b : ℝ) ^ n * (π ^ 2) ^ (n - j) = (a : ℝ) ^ (n - j) * b ^ j := by
    have : n = (n - j) + j := by have := Finset.mem_range.mp hj; omega
    rw [← h, mul_pow]
    conv_lhs => rw [this, pow_add]
    rw [Nat.add_sub_cancel]; ring
  choose u hu using at_zero n
  choose v hv using at_one n
  refine ⟨⟨∑ j ∈ Finset.range (n + 1), (-1) ^ j * ((a : ℤ) ^ (n - j) * b ^ j) * u (2 * j), ?_⟩,
    ⟨∑ j ∈ Finset.range (n + 1), (-1) ^ j * ((a : ℤ) ^ (n - j) * b ^ j) * v (2 * j), ?_⟩⟩
  · rw [F, eval_finsetSum]; push_cast
    exact Finset.sum_congr rfl fun i hi => by rw [eval_mul, eval_C, hu, co i hi]
  · rw [F, eval_finsetSum]; push_cast
    exact Finset.sum_congr rfl fun i hi => by rw [eval_mul, eval_C, hv, co i hi]

/-- Step 2: `π ∫ a^n f(x) sin(πx) dx = F(0) + F(1)`. -/
lemma integral (n a b : ℕ) (h : (b : ℝ) * π ^ 2 = a) :
    π * ∫ x in (0 : ℝ)..1, (a : ℝ) ^ n * (f n).eval x * sin (π * x) =
      (F n b).eval 0 + (F n b).eval 1 := by
  have d (x : ℝ) : HasDerivAt
      (fun x => (derivative (F n b)).eval x * sin (π * x) - π * (F n b).eval x * cos (π * x))
      (π ^ 2 * ((a : ℝ) ^ n * (f n).eval x * sin (π * x))) x := by
    have l : HasDerivAt (fun x => π * x) π x := by simpa using (hasDerivAt_id x).const_mul π
    refine ((((derivative (F n b)).hasDerivAt x).fun_mul l.sin).fun_sub
      ((((F n b).hasDerivAt x).const_mul π).fun_mul l.cos)).congr_deriv ?_
    have := congrArg (eval x) (cancel n a b h)
    simp only [eval_add, eval_mul, eval_C] at this
    linear_combination sin (π * x) * this
  have i := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun x _ => d x)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_const_mul] at i
  simp only [mul_one, mul_zero, sin_pi, cos_pi, sin_zero, cos_zero] at i
  refine mul_left_cancel₀ pi_ne_zero ?_
  linear_combination i

/-- The integral is positive and at most `a^n/n!`. -/
lemma size (n a : ℕ) (ha : 0 < a) : 0 < ∫ x in (0 : ℝ)..1, (a : ℝ) ^ n * (f n).eval x * sin (π * x) ∧
    ∫ x in (0 : ℝ)..1, (a : ℝ) ^ n * (f n).eval x * sin (π * x) ≤ (a : ℝ) ^ n / n ! := by
  have c : Continuous fun x : ℝ => (a : ℝ) ^ n * (f n).eval x * sin (π * x) := by fun_prop
  have a0 : (0 : ℝ) < a := by exact_mod_cast ha
  refine ⟨intervalIntegral.intervalIntegral_pos_of_pos_on (c.intervalIntegrable _ _)
    (fun x hx => mul_pos (mul_pos (by positivity) (f_pos n hx.1 hx.2))
      (sin_pos_of_pos_of_lt_pi (mul_pos pi_pos hx.1) (by nlinarith [pi_pos, hx.2]))) one_pos, ?_⟩
  have := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (g := fun _ => (a : ℝ) ^ n / n !) zero_le_one
    (c.intervalIntegrable 0 1) (continuous_const.intervalIntegrable 0 1) fun x hx => by
      obtain ⟨u, v⟩ := f_le n hx.1 hx.2
      calc (a : ℝ) ^ n * (f n).eval x * sin (π * x) ≤ (a : ℝ) ^ n * (f n).eval x * 1 := by
            gcongr; exact sin_le_one _
        _ ≤ (a : ℝ) ^ n * (1 / n !) * 1 := by gcongr
        _ = _ := by ring
  simpa using this

/-- The square of `π` is irrational. -/
lemma square : Irrational (π ^ 2) := by
  rintro ⟨r, hr⟩
  have r0 : 0 < r := by
    have : (0 : ℝ) < r := by rw [hr]; positivity
    exact_mod_cast this
  -- `π² = a/b`
  obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (Rat.num_pos.mpr r0).le
  have a0 : 0 < a := by have := Rat.num_pos.mpr r0; omega
  have h : (r.den : ℝ) * π ^ 2 = a := by
    have : (r.den : ℝ) * r = r.num := by exact_mod_cast Rat.den_mul_eq_num r
    rw [← hr, this, ha]; simp
  -- Step 3
  have lim : Tendsto (fun n : ℕ => π * ((a : ℝ) ^ n / n !)) atTop (𝓝 0) := by
    simpa using (FloorSemiring.tendsto_pow_div_factorial_atTop (a : ℝ)).const_mul π
  obtain ⟨n, hn⟩ := (lim.eventually_lt_const one_pos).exists
  obtain ⟨⟨u, hu⟩, v, hv⟩ := values n a r.den h
  obtain ⟨p, q⟩ := size n a a0
  have key := integral n a r.den h
  rw [hu, hv] at key
  have low : (0 : ℝ) < (u + v : ℤ) := by push_cast; rw [← key]; exact mul_pos pi_pos p
  have up : ((u + v : ℤ) : ℝ) < 1 := by
    push_cast; rw [← key]
    exact (mul_le_mul_of_nonneg_left q pi_pos.le).trans_lt hn
  have h1 : 0 < u + v := by exact_mod_cast low
  have h2 : u + v < 1 := by exact_mod_cast up
  omega

/-- `nt.irrational.pi-squared`, by the proof `nt.irrational.pi-squared.proof`: the numbers `π²`,
`π` and `∑_{n ≥ 1} 1/n²` are irrational. -/
theorem piSquared : Irrational (π ^ 2) ∧ Irrational π ∧ Irrational (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 2) := by
  refine ⟨square, square.of_pow 2, ?_⟩
  have s : ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 2 = π ^ 2 / 6 := by
    have := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
    simpa using this.tsum_eq
  rw [s]
  exact_mod_cast square.div_natCast (m := 6) (by norm_num)

end Arche.Lessons.Next.N5Irrational.PiSquared
