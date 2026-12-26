import Arche.Lessons.Approximation.ZetaThreeIntegrals
import Arche.Lessons.Next.N5Irrational.LcmUpper
import Arche.Lessons.Next.N5Irrational.Test

/-! Good fractions for the logarithm of two (`nt.irrational.log-two`). The polynomials `P_n`, the
formula of Rodrigues and the `n` integrations by parts are shared with the integrals for `ζ(3)`. -/

namespace Arche.Lessons.Next.N5Irrational.LogTwo
open Polynomial Filter Topology
open Arche.Lessons.Approximation.ZetaThreeIntegrals (P c rodrigues parts)
open Arche.Lessons.Next.N5Irrational.LcmUpper (d d_pos lcmUpper)
open scoped Nat

/-- The integer `a_n`. -/
def a (n : ℕ) : ℕ := ∑ k ∈ Finset.range (n + 1), n.choose k * (n + k).choose k

/-- The integral `∫ P_n(x)/(1+x) dx`. -/
noncomputable def I (n : ℕ) : ℝ := ∫ x in (0 : ℝ)..1, P n x / (1 + x)

/-! ### Step 1 -/

/-- Both forms of `P_n` agree. -/
lemma forms (n : ℕ) (x : ℝ) : 1 / (n ! : ℝ) * iteratedDeriv n (fun x => x ^ n * (1 - x) ^ n) x =
    ∑ k ∈ Finset.range (n + 1), (-1) ^ k * (n.choose k : ℝ) * (n + k).choose k * x ^ k := by
  have it (q : ℝ[X]) (m : ℕ) : iteratedDeriv m (fun x => q.eval x) =
      fun x => (derivative^[m] q).eval x := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [iteratedDeriv_succ, ih]
      funext y
      rw [Polynomial.deriv, Function.iterate_succ_apply']
  have e : (fun x : ℝ => x ^ n * (1 - x) ^ n) =
      fun x => (Arche.Lessons.Approximation.ZetaThreeIntegrals.F n).eval x := by
    funext y; simp [Arche.Lessons.Approximation.ZetaThreeIntegrals.F]
  have f0 : (n ! : ℝ) ≠ 0 := by positivity
  rw [e, it]
  beta_reduce
  rw [← rodrigues, one_div, inv_mul_cancel_left₀ f0, P]
  exact Finset.sum_congr rfl fun k _ => by simp [c]

/-- `P_n` as a polynomial with integer coefficients. -/
noncomputable def p (n : ℕ) : ℤ[X] := ∑ k ∈ Finset.range (n + 1), C (c n k) * X ^ k

lemma p_eval (n : ℕ) (x : ℝ) : aeval x (p n) = P n x := by simp [p, P]

/-- `P_n(-1) = a_n`. -/
lemma p_neg_one (n : ℕ) : (p n).eval (-1) = a n := by
  rw [p, eval_finsetSum, a]; push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  have : ((-1 : ℤ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; simp
  simp only [eval_mul, eval_C, eval_pow, eval_X, c]
  linear_combination (n.choose k * (n + k).choose k : ℤ) * this

/-- The quotient `Q` in `P_n = a_n + (1+x) Q`. -/
noncomputable def Q (n : ℕ) : ℤ[X] := p n /ₘ (X - C (-1))

lemma division (n : ℕ) (x : ℝ) : P n x = a n + (1 + x) * aeval x (Q n) := by
  have h := modByMonic_add_div (p n) (X - C (-1))
  rw [modByMonic_X_sub_C_eq_C_eval, p_neg_one] at h
  have := congrArg (aeval x) h
  rw [p_eval] at this
  rw [← this, Q]
  generalize p n /ₘ (X - C (-1)) = q
  simp only [map_add, map_mul, map_sub, aeval_X, aeval_C]
  simp only [algebraMap_int_eq, eq_intCast]
  push_cast; ring

/-- The degree of `Q` is at most `n-1`; for `n = 0` there is no member at all. -/
lemma Q_support (n k : ℕ) (hk : k ∈ (Q n).support) : k < n := by
  have hp : (p n).degree ≤ n := by
    refine (degree_sum_le _ _).trans (Finset.sup_le fun k hk => ?_)
    refine (degree_C_mul_X_pow_le _ _).trans ?_
    exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have q0 : p n ≠ 0 := by
    intro h
    have := p_neg_one n
    rw [h, eval_zero] at this
    have pos : 0 < a n := Finset.sum_pos (fun k hk => Nat.mul_pos
      (Nat.choose_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))) (Nat.choose_pos (by omega))) (by simp)
    omega
  have lt := degree_divByMonic_lt (p n) (X - C (-1)) q0 (by rw [degree_X_sub_C]; norm_num)
  have := (le_degree_of_mem_supp k hk).trans_lt (lt.trans_le hp)
  exact_mod_cast this

/-- The rational number `b_n = -∫ Q`. -/
noncomputable def b (n : ℕ) : ℚ := -∑ k ∈ (Q n).support, ((Q n).coeff k : ℚ) * (1 / ((k : ℚ) + 1))

lemma int_Q (n : ℕ) : ∫ x in (0 : ℝ)..1, aeval x (Q n) = -(b n : ℝ) := by
  have e (x : ℝ) : aeval x (Q n) = ∑ k ∈ (Q n).support, ((Q n).coeff k : ℝ) * x ^ k := by
    rw [aeval_eq_sum_range' (Nat.lt_succ_self _)]
    simp only [zsmul_eq_mul]
    refine (Finset.sum_subset (fun k hk => ?_) fun k _ hk => ?_).symm
    · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (le_natDegree_of_mem_supp k hk))
    · rw [notMem_support_iff.mp hk]; simp
  simp_rw [e]
  rw [intervalIntegral.integral_finsetSum fun k _ =>
    (Continuous.intervalIntegrable (by fun_prop) _ _), b]
  push_cast
  rw [neg_neg]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [intervalIntegral.integral_const_mul, integral_pow]; simp

lemma int_inv : ∫ x in (0 : ℝ)..1, 1 / (1 + x) = Real.log 2 := by
  have := intervalIntegral.integral_comp_add_left (a := 0) (b := 1) (fun x : ℝ => 1 / x) 1
  rw [this, integral_one_div_of_pos (by norm_num) (by norm_num)]; norm_num

lemma cont_inv {g : ℝ → ℝ} (hg : Continuous g) (k : ℕ) :
    IntervalIntegrable (fun x : ℝ => g x / (1 + x) ^ k) MeasureTheory.volume 0 1 := by
  refine ContinuousOn.intervalIntegrable (hg.continuousOn.div (by fun_prop) fun x hx => ?_)
  rw [Set.uIcc_of_le zero_le_one] at hx
  have := hx.1
  positivity

/-- Step 1: the value of the integral. -/
lemma value (n : ℕ) : I n = a n * Real.log 2 - b n := by
  have h : I n = ∫ x in (0 : ℝ)..1, ((a n : ℝ) * (1 / (1 + x)) + aeval x (Q n)) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le zero_le_one] at hx
    have : 1 + x ≠ 0 := by have := hx.1; positivity
    simp only [division n x]
    field_simp
  rw [h, intervalIntegral.integral_add
    ((by simpa using cont_inv (g := fun _ => 1) (by fun_prop) 1 : IntervalIntegrable
      (fun x : ℝ => 1 / (1 + x)) MeasureTheory.volume 0 1).const_mul _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul, int_inv, int_Q]
  ring

/-- Step 1: `d_n b_n` is an integer. -/
lemma denominators (n : ℕ) : ∃ m : ℤ, (d n : ℚ) * b n = m := by
  have h (k : ℕ) : ∃ m : ℤ, k ∈ (Q n).support → (d n : ℚ) * (1 / ((k : ℚ) + 1)) = m := by
    by_cases hk : k ∈ (Q n).support
    · obtain ⟨m, hm⟩ : k + 1 ∣ d n := Finset.dvd_lcm (f := id)
        (Finset.mem_Icc.mpr ⟨by omega, Q_support n k hk⟩)
      refine ⟨m, fun _ => ?_⟩
      have : (k : ℚ) + 1 ≠ 0 := by positivity
      rw [hm]; push_cast; field_simp
    · exact ⟨0, fun h => absurd h hk⟩
  choose m hm using h
  refine ⟨-∑ k ∈ (Q n).support, (Q n).coeff k * m k, ?_⟩
  rw [b, mul_neg, Finset.mul_sum]; push_cast
  congr 1
  exact Finset.sum_congr rfl fun k hk => by rw [← hm k hk]; ring

/-! ### Step 2 -/

/-- Step 2: `n` integrations by parts. -/
lemma second (n : ℕ) : I n = ∫ x in (0 : ℝ)..1, x ^ n * (1 - x) ^ n / (1 + x) ^ (n + 1) := by
  have := parts n 1 1 one_pos zero_le_one
  simpa [I, div_eq_mul_inv] using this

/-! ### Step 3 -/

/-- The largest value of `x(1-x)/(1+x)`. -/
lemma largest {x : ℝ} (h0 : 0 ≤ x) : x * (1 - x) / (1 + x) ≤ 3 - 2 * √2 := by
  have s : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  rw [div_le_iff₀ (by positivity)]
  have : (3 - 2 * √2) * (1 + x) - x * (1 - x) = (x - (√2 - 1)) ^ 2 := by linear_combination -s
  nlinarith [sq_nonneg (x - (√2 - 1))]

lemma numeric : 0 < 3 - 2 * √2 ∧ 3 - 2 * √2 < 0.172 := by
  constructor
  · have : √2 < 1.5 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  · have : 1.414 < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
    linarith

/-- Step 3. -/
lemma size (n : ℕ) : 0 < I n ∧ I n < (3 - 2 * √2) ^ n := by
  have i := cont_inv (g := fun x => x ^ n * (1 - x) ^ n) (by fun_prop) (n + 1)
  rw [second]
  refine ⟨intervalIntegral.intervalIntegral_pos_of_pos_on i (fun x hx => ?_) one_pos, ?_⟩
  · have := hx.1
    have : 0 < 1 - x := by linarith [hx.2]
    positivity
  have j : IntervalIntegrable (fun x : ℝ => (3 - 2 * √2) ^ n * (1 / (1 + x))) MeasureTheory.volume 0 1 :=
    (by simpa using cont_inv (g := fun _ => 1) (by fun_prop) 1 : IntervalIntegrable
      (fun x : ℝ => 1 / (1 + x)) MeasureTheory.volume 0 1).const_mul _
  have le := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) zero_le_one i j fun x hx => by
    have x0 := hx.1
    have x1 : 0 ≤ 1 - x := by linarith [hx.2]
    calc x ^ n * (1 - x) ^ n / (1 + x) ^ (n + 1) = (x * (1 - x) / (1 + x)) ^ n * (1 / (1 + x)) := by
          rw [div_pow, mul_pow, pow_succ]; field_simp
      _ ≤ _ := by gcongr; exact largest x0
  rw [intervalIntegral.integral_const_mul, int_inv] at le
  have l : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  exact le.trans_lt (mul_lt_of_lt_one_right (pow_pos numeric.1 n) l)

/-! ### Step 4 -/

/-- Step 4: multiplied by `d_n` the integrals still tend to `0`. -/
lemma tends : Tendsto (fun n => (d n : ℝ) * I n) atTop (𝓝 0) := by
  have g : Tendsto (fun n : ℕ => (0.54 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  refine squeeze_zero' (Eventually.of_forall fun n => mul_nonneg (Nat.cast_nonneg _) (size n).1.le)
    ?_ g
  filter_upwards [eventually_atTop.mpr lcmUpper.2] with n hn
  calc (d n : ℝ) * I n ≤ 3.1 ^ n * 0.172 ^ n := by
        refine mul_le_mul hn ((size n).2.le.trans ?_) (size n).1.le (by positivity)
        exact pow_le_pow_left₀ numeric.1.le numeric.2.le n
    _ = (3.1 * 0.172) ^ n := (mul_pow _ _ _).symm
    _ ≤ _ := by gcongr; norm_num

/-- The first combinations. -/
lemma examples : I 1 = 3 * Real.log 2 - 2 ∧ I 2 = 13 * Real.log 2 - 9 := by
  have i1 : IntervalIntegrable (fun x : ℝ => 1 / (1 + x)) MeasureTheory.volume 0 1 := by
    simpa using cont_inv (g := fun _ => 1) (by fun_prop) 1
  constructor
  · have h : I 1 = ∫ x in (0 : ℝ)..1, (3 * (1 / (1 + x)) + (-2)) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le zero_le_one] at hx
      have : 1 + x ≠ 0 := by have := hx.1; positivity
      simp only [P, c, Finset.sum_range_succ, Finset.sum_range_zero]
      norm_num [Nat.choose]
      field_simp; ring
    rw [h, intervalIntegral.integral_add (i1.const_mul _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, int_inv]
    simp; ring
  · have h : I 2 = ∫ x in (0 : ℝ)..1, (13 * (1 / (1 + x)) + (6 * x - 12)) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le zero_le_one] at hx
      have : 1 + x ≠ 0 := by have := hx.1; positivity
      simp only [P, c, Finset.sum_range_succ, Finset.sum_range_zero]
      norm_num [Nat.choose]
      field_simp; ring
    have q : ∫ x in (0 : ℝ)..1, (6 * x - 12) = -9 := by
      rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        intervalIntegrable_const, intervalIntegral.integral_const_mul, integral_id]
      norm_num
    rw [h, intervalIntegral.integral_add (i1.const_mul _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, int_inv, q]
    ring

/-- `nt.irrational.log-two`, by the proof `nt.irrational.log-two.proof`. Here `P n x` is the sum in
the first line, `d n` the least common multiple of `1, …, n`, and `a n = ∑ C(n,k) C(n+k,k)`. -/
theorem logTwo :
    (∀ n x, P n x = ∑ k ∈ Finset.range (n + 1), (-1) ^ k * (n.choose k : ℝ) * (n + k).choose k * x ^ k ∧
      P n x = 1 / (n ! : ℝ) * iteratedDeriv n (fun x => x ^ n * (1 - x) ^ n) x) ∧
    ∃ b : ℕ → ℚ,
      (∀ n, ∫ x in (0 : ℝ)..1, P n x / (1 + x) = a n * Real.log 2 - b n ∧
        ∃ m : ℤ, (d n : ℚ) * b n = m) ∧
      ((∀ n, 0 < a n * Real.log 2 - b n ∧ a n * Real.log 2 - b n < (3 - 2 * √2) ^ n) ∧
        3 - 2 * √2 < 0.172) ∧
      (∃ A B : ℕ → ℤ, (∀ n, (A n : ℚ) = d n * a n ∧ (B n : ℚ) = d n * b n) ∧
        (∀ n, 0 < A n * Real.log 2 - B n) ∧
        Tendsto (fun n => A n * Real.log 2 - B n) atTop (𝓝 0)) ∧
      Irrational (Real.log 2) ∧
      (a 1 = 3 ∧ b 1 = 2) ∧ (a 2 = 13 ∧ b 2 = 9) := by
  have sum (n : ℕ) (x : ℝ) : P n x =
      ∑ k ∈ Finset.range (n + 1), (-1) ^ k * (n.choose k : ℝ) * (n + k).choose k * x ^ k :=
    Finset.sum_congr rfl fun k _ => by simp [c]
  choose B hB using denominators
  have comb (n : ℕ) : ((d n * a n : ℕ) : ℤ) * Real.log 2 - B n = d n * I n := by
    have : (d n : ℝ) * b n = B n := by exact_mod_cast hB n
    rw [value, ← this]; push_cast; ring
  have pos (n : ℕ) : 0 < ((d n * a n : ℕ) : ℤ) * Real.log 2 - B n := by
    rw [comb]; exact mul_pos (by exact_mod_cast d_pos n) (size n).1
  have lim : Tendsto (fun n => ((d n * a n : ℕ) : ℤ) * Real.log 2 - B n) atTop (𝓝 0) := by
    simp_rw [comb]; exact tends
  have a1 : a 1 = 3 := by decide
  have a2 : a 2 = 13 := by decide
  refine ⟨fun n x => ⟨sum n x, by rw [forms, sum]⟩, b, fun n => ⟨value n, B n, hB n⟩,
    ⟨fun n => by rw [← value]; exact size n, numeric.2⟩,
    ⟨fun n => (d n * a n : ℕ), B, fun n => ⟨by push_cast; rfl, (hB n).symm⟩, pos, lim⟩, ?_,
    ⟨a1, ?_⟩, a2, ?_⟩
  · refine (Test.test (Real.log 2)).1.mpr fun ε he => ?_
    obtain ⟨n, hn⟩ := (lim.eventually_lt_const he).exists
    exact ⟨B n, (d n * a n : ℕ), abs_pos.mpr (pos n).ne', by rwa [abs_of_pos (pos n)]⟩
  · have := value 1
    rw [examples.1, a1] at this
    have : (b 1 : ℝ) = 2 := by push_cast at this; linarith
    exact_mod_cast this
  · have := value 2
    rw [examples.2, a2] at this
    have : (b 2 : ℝ) = 9 := by push_cast at this; linarith
    exact_mod_cast this

end Arche.Lessons.Next.N5Irrational.LogTwo
