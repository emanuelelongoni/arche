/-
Copyright (c) 2021 Ashvni Narayanan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ashvni Narayanan, David Loeffler
-/
import Mathlib
namespace Arche.Lessons.GammaFunction.Bernoulli
open Finset intervalIntegral
open scoped Interval
local notation "B" => bernoulliFun

-- Coefficient calculation adapted from Mathlib.NumberTheory.BernoulliPolynomials.
open Nat Polynomial in
theorem polyStep (k : ℕ) :
    Polynomial.derivative (Polynomial.bernoulli (k + 1)) = (k + 1) * Polynomial.bernoulli k := by
  simp_rw [Polynomial.bernoulli, derivative_sum, derivative_monomial, Nat.sub_sub, Nat.add_sub_add_right]
  -- LHS sum has an extra term, but the coefficient is zero:
  rw [range_add_one, sum_insert notMem_range_self, tsub_self, cast_zero, mul_zero,
    map_zero, zero_add, mul_sum]
  -- the rest of the sum is termwise equal:
  refine sum_congr rfl fun m _ => ?_
  conv_rhs => rw [← Nat.cast_one, ← Nat.cast_add, ← C_eq_natCast, C_mul_monomial, mul_comm]
  rw [mul_assoc, mul_assoc, ← Nat.cast_mul, ← Nat.cast_mul]
  congr 3
  rw [(choose_mul_succ_eq k m).symm]

/-- ana.gamma.bernoulli.proof (a), derivative. -/
theorem derivative (n : ℕ) (x : ℝ) :
    HasDerivAt (B (n+1)) (((n:ℝ)+1) * B n x) x := by
  convert! ((Polynomial.bernoulli (n+1)).map (algebraMap ℚ ℝ)).hasDerivAt x using 1
  simp [bernoulliFun, Polynomial.derivative_map, polyStep]

lemma constant {f : ℝ → ℝ} (h : ∀ x, HasDerivAt f 0 x) (x y : ℝ) : f x = f y :=
  is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt) (fun t => (h t).deriv) x y

lemma ends (n : ℕ) (hn : n ≠ 1) : B n 1 = B n 0 := by
  rw [bernoulliFun_eval_zero, bernoulliFun, Polynomial.eval_one_map, eq_ratCast]
  suffices (Polynomial.bernoulli n).eval 1 = bernoulli n by rw [this]
  simp only [Polynomial.bernoulli, Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_monomial, one_pow, mul_one, sum_range_succ, Nat.choose_self, Nat.cast_one,
    (bernoulli _).mul_comm, sum_bernoulli, ite_eq_right hn, zero_add, one_mul]

/-- ana.gamma.bernoulli.proof (b), the difference polynomial. -/
theorem difference (n : ℕ) (x : ℝ) :
    B (n+1) (x+1) - B (n+1) x = (n+1 : ℝ) * x^n := by
  induction n generalizing x with
  | zero => simp [bernoulliFun_one]
  | succ n ih =>
    let D := fun y : ℝ => B (n+2) (y+1) - B (n+2) y - ((n:ℝ)+1+1)*y^(n+1)
    have hd : ∀ y, HasDerivAt D 0 y := by
      intro y
      convert! (((derivative (n+1) (y+1)).comp y ((hasDerivAt_id' y).add_const 1)).sub
        (derivative (n+1) y)).sub (((hasDerivAt_pow (n+1) y)).const_mul ((n:ℝ)+1+1)) using 1
      simp only [Nat.cast_succ, Nat.add_sub_cancel]
      linear_combination -((n:ℝ)+1+1) * ih y
    have h := constant hd x 0
    simp only [D, zero_add, ends (n+2) (by omega), sub_self, zero_pow (Nat.succ_ne_zero n),
      mul_zero] at h
    simpa only [Nat.cast_succ] using sub_eq_zero.mp h

/-- ana.gamma.bernoulli.proof (b), telescoping. The zero term vanishes for k positive. -/
theorem powers (k N : ℕ) (hk : 1 ≤ k) :
    ∑ i ∈ range N, (i:ℝ)^k = (B (k+1) N - bernoulli (k+1)) / (k+1:ℝ) := by
  rw [eq_div_iff (by positivity), mul_comm, mul_sum, ← bernoulliFun_eval_zero]
  simp_rw [← difference]
  simpa only [Nat.cast_zero, Nat.cast_succ] using
    sum_range_sub (fun i : ℕ => B (k+1) i) N

/-- ana.gamma.bernoulli.proof (a), mean by the fundamental theorem. -/
theorem mean (n : ℕ) (hn : 1 ≤ n) : ∫ x in (0:ℝ)..1, B n x = 0 := by
  have d (x : ℝ) : HasDerivAt (fun y => B (n+1) y / (n+1:ℝ)) (B n x) x := by
    convert (derivative n x).div_const ((n:ℝ)+1) using 1
    field_simp
  rw [integral_eq_sub_of_hasDerivAt (fun x _ => d x) (intervalIntegrable_bernoulliFun n _ _)]
  have h := difference n 0
  simp [zero_pow (by omega : n ≠ 0)] at h
  rw [sub_eq_zero.mp h, sub_self]

/-- ana.gamma.bernoulli.proof (c), determination of the constant by its integral. -/
theorem symmetry (n : ℕ) (x : ℝ) : B n (1-x) = (-1:ℝ)^n * B n x := by
  induction n generalizing x with
  | zero => simp [bernoulliFun_zero]
  | succ n ih =>
    let E := fun y : ℝ => B (n+1) (1-y) - (-1:ℝ)^(n+1)*B (n+1) y
    have hd : ∀ y, HasDerivAt E 0 y := by
      intro y
      convert! ((derivative n (1-y)).comp y ((hasDerivAt_id' y).const_sub 1)).sub
        ((derivative n y).const_mul ((-1:ℝ)^(n+1))) using 1
      rw [ih, pow_succ]; ring
    have h : (∫ y in (0:ℝ)..1, E y) = E x := by
      conv_lhs => rw [show E = fun _ => E x from funext (fun y => constant hd y x)]
      simp
    have c := continuous_bernoulliFun (n+1)
    unfold E at h
    have l : Continuous (fun y : ℝ => B (n+1) (1-y)) := by fun_prop
    have r : Continuous (fun y : ℝ => (-1:ℝ)^(n+1)*B (n+1) y) := by fun_prop
    rw [integral_sub (l.intervalIntegrable _ _) (r.intervalIntegrable _ _), integral_comp_sub_left,
      integral_const_mul, sub_self, sub_zero, mean _ (by omega), mul_zero, sub_zero] at h
    exact sub_eq_zero.mp h.symm

/-- ana.gamma.bernoulli.proof (c), vanishing odd Bernoulli numbers. -/
theorem oddZero (n : ℕ) (hn : 3 ≤ n) (ho : Odd n) : bernoulli n = 0 := by
  have h := symmetry n 0
  rw [sub_zero, ends n (by omega), ho.neg_one_pow, bernoulliFun_eval_zero] at h
  have : (bernoulli n : ℝ) = 0 := by linarith
  exact_mod_cast this


/-- ana.gamma.bernoulli.proof. The derivative, difference and power sum,
zero mean, reflection and odd vanishing. -/
theorem identities :
    (∀ n x, HasDerivAt (B (n+1)) (((n:ℝ)+1) * B n x) x) ∧
    (∀ n x, B (n+1) (x+1) - B (n+1) x = (n+1:ℝ)*x^n) ∧
    (∀ k N : ℕ, 1 ≤ k → ∑ i ∈ range N, (i:ℝ)^k =
      (B (k+1) N - bernoulli (k+1)) / (k+1:ℝ)) ∧
    (∀ n, 1 ≤ n → ∫ x in (0:ℝ)..1, B n x = 0) ∧
    (∀ n x, B n (1-x) = (-1:ℝ)^n * B n x) ∧
    (∀ n, 3 ≤ n → Odd n → bernoulli n = 0) :=
  ⟨derivative, difference, powers, mean, symmetry, oddZero⟩
end Arche.Lessons.GammaFunction.Bernoulli
