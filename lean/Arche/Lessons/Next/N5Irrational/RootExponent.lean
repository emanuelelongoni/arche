import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Algebra.Polynomial.SumIteratedDerivative
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Tactic

/-! The power of `e` with the exponent `√2` is irrational (`nt.irrational.root-exponent`).
The factor `1/(p-1)!` of the prose is kept outside: `P = (p-1)! f` and `S = (p-1)! F`. -/

namespace Arche.Lessons.Next.N5Irrational.RootExponent
open Polynomial Filter Topology
open scoped Nat

/-- The polynomial `(p-1)! f = x^{p-1} (x² - 2)^p` with integer coefficients. -/
noncomputable def P (p : ℕ) : ℤ[X] := X ^ (p - 1) * (X ^ 2 - 2) ^ p

/-- The value of `(p-1)! F = (p-1)! (f + f' + f'' + ⋯)` at a real number. -/
noncomputable def S (p : ℕ) (t : ℝ) : ℝ := aeval t (sumIDeriv (P p))

lemma P_eval (p : ℕ) (x : ℝ) : aeval x (P p) = x ^ (p - 1) * (x ^ 2 - 2) ^ p := by
  have : aeval x (2 : ℤ[X]) = 2 := map_ofNat _ 2
  simp [P, this]

/-- Step 1: an equation with both roots. -/
lemma equation (h : ¬ Irrational (Real.exp √2)) : ∃ a₀ a₁ : ℤ, a₀ ≠ 0 ∧ 1 ≤ a₁ ∧
    (a₀ : ℝ) + a₁ * (Real.exp √2 + Real.exp (-√2)) = 0 := by
  obtain ⟨r, hr⟩ := not_not.mp h
  let q : ℚ := r + r⁻¹
  have hq : (q : ℝ) = Real.exp √2 + Real.exp (-√2) := by
    simp only [q]; push_cast; rw [hr, Real.exp_neg]
  have q0 : 0 < q := by
    have : (0 : ℝ) < q := by rw [hq]; positivity
    exact_mod_cast this
  refine ⟨-q.num, q.den, neg_ne_zero.mpr (Rat.num_pos.mpr q0).ne', by exact_mod_cast q.den_pos, ?_⟩
  rw [← hq]
  have : (q.den : ℝ) * q = q.num := by exact_mod_cast Rat.den_mul_eq_num q
  push_cast; linarith

/-! ### Step 2 -/

/-- A polynomial with integer coefficients has the values `u + v√2` and `u - v√2` at the two roots. -/
lemma conjugate (g : ℤ[X]) : ∃ u v : ℤ, aeval √2 g = (u + v * √2 : ℝ) ∧ aeval (-√2) g = (u - v * √2 : ℝ) := by
  have s : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
  induction g using Polynomial.induction_on' with
  | add f g hf hg =>
    obtain ⟨u, v, h1, h2⟩ := hf
    obtain ⟨u', v', h1', h2'⟩ := hg
    exact ⟨u + u', v + v', by rw [map_add, h1, h1']; push_cast; ring,
      by rw [map_add, h2, h2']; push_cast; ring⟩
  | monomial n a =>
    induction n with
    | zero => exact ⟨a, 0, by simp, by simp⟩
    | succ n ih =>
      obtain ⟨u, v, h1, h2⟩ := ih
      refine ⟨2 * v, u, ?_, ?_⟩
      · rw [← monomial_mul_X, map_mul, h1, aeval_X]; push_cast; linear_combination (v : ℝ) * s
      · rw [← monomial_mul_X, map_mul, h2, aeval_X]; push_cast; linear_combination (v : ℝ) * s

/-- Step 2: the polynomial `(p-1)! f` is divisible by `(x ∓ √2)^p`, so the derivatives of an order
below `p` vanish at the roots and the others have the factor `p!`. The sum of `F` at both roots is
`2pu`. -/
lemma roots (p : ℕ) : ∃ u : ℤ, S p √2 + S p (-√2) = p ! * (2 * u) := by
  obtain ⟨g, -, hg⟩ := aeval_sumIDeriv (A := ℝ) (P p) p
  have s : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have fac : (P p).map (algebraMap ℤ ℝ) = X ^ (p - 1) * ((X - C √2) ^ p * (X - C (-√2)) ^ p) := by
    have e : (X - C √2) * (X - C (-√2)) = (X ^ 2 - 2 : ℝ[X]) := by
      have : C √2 * C √2 = (2 : ℝ[X]) := by rw [← C_mul, ← sq, s]; rfl
      rw [C_neg]; linear_combination -this
    rw [← mul_pow, e]
    simp [P]
  obtain ⟨u, v, h1, h2⟩ := conjugate g
  refine ⟨u, ?_⟩
  rw [S, S, hg √2 (by rw [fac]; exact ⟨X ^ (p - 1) * (X - C (-√2)) ^ p, by ring⟩),
    hg (-√2) (by rw [fac]; exact ⟨X ^ (p - 1) * (X - C √2) ^ p, by ring⟩), h1, h2]
  simp only [nsmul_eq_mul]
  ring

/-! ### Step 3 -/

/-- `F(0)` is `(-2)^p` plus a multiple of `p`. -/
lemma zero (p : ℕ) (hp : 0 < p) : ∃ m : ℤ, S p 0 = (p - 1)! * ((-2) ^ p + p * m) := by
  obtain ⟨g, -, hg⟩ := aeval_sumIDeriv_of_pos (A := ℝ) (P p) hp Int.cast_injective
  have := hg 0 (p' := (X ^ 2 - 2) ^ p) (by simp [P])
  refine ⟨g.eval 0, ?_⟩
  have e : aeval (0 : ℝ) g = (g.eval 0 : ℤ) := by
    rw [← map_zero (algebraMap ℤ ℝ), aeval_algebraMap_apply]; simp
  rw [S, this, e, ← Nat.mul_factorial_pred hp.ne']
  simp only [nsmul_eq_mul, eval_pow, eval_sub, eval_X, eval_ofNat]
  push_cast
  ring

/-- Step 3: for a prime `p > 2` with `p > |a₀|` the number `J` is an integer different from `0`. -/
lemma nonzero {p : ℕ} (hp : p.Prime) (h2 : 2 < p) {a₀ : ℤ} (a₁ : ℤ) (h0 : a₀ ≠ 0) (ha : |a₀| < p) :
    ∃ J : ℤ, J ≠ 0 ∧ a₀ * S p 0 + a₁ * (S p √2 + S p (-√2)) = (p - 1)! * J := by
  obtain ⟨m, hm⟩ := zero p hp.pos
  obtain ⟨u, hu⟩ := roots p
  refine ⟨a₀ * (-2) ^ p + p * (a₀ * m + a₁ * (2 * u)), fun h => ?_, ?_⟩
  · have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have d : (p : ℤ) ∣ a₀ * (-2) ^ p := ⟨-(a₀ * m + a₁ * (2 * u)), by linarith⟩
    rcases hpz.dvd_or_dvd d with d | d
    · exact absurd (Int.eq_zero_of_abs_lt_dvd d ha) h0
    · have := hpz.dvd_of_dvd_pow d
      rw [dvd_neg] at this
      have := Int.le_of_dvd (by norm_num) this
      omega
  · rw [hm, hu, ← Nat.mul_factorial_pred hp.ne_zero]; push_cast; ring

/-! ### Step 4 -/

/-- `I(t) = e^t F(0) - F(t)`. -/
lemma integral (p : ℕ) (t : ℝ) :
    ∫ u in (0 : ℝ)..t, Real.exp (t - u) * aeval u (P p) = Real.exp t * S p 0 - S p t := by
  have d (u : ℝ) : HasDerivAt (fun u => -(Real.exp (t - u) * S p u))
      (Real.exp (t - u) * aeval u (P p)) u := by
    have e := ((hasDerivAt_id u).const_sub t).exp
    refine (e.mul ((sumIDeriv (P p)).hasDerivAt_aeval u)).neg.congr_deriv ?_
    have := congrArg (aeval u) (sumIDeriv_eq_self_add (P p))
    rw [map_add] at this
    simp only [id]
    linear_combination Real.exp (t - u) * this
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => d x)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp; ring

/-- For `t = ±√2` the integral is at most `√2 e^{√2} 2^{p-1} 2^p`. -/
lemma bound (p : ℕ) {t : ℝ} (ht : |t| = √2) :
    |∫ u in (0 : ℝ)..t, Real.exp (t - u) * aeval u (P p)| ≤ Real.exp √2 * (2 ^ (p - 1) * 2 ^ p) * √2 := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
    (f := fun u => Real.exp (t - u) * aeval u (P p)) (C := Real.exp √2 * (2 ^ (p - 1) * 2 ^ p)) ?_
  · simpa [ht] using h
  intro u hu
  have s : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have r0 := Real.sqrt_nonneg 2
  have r2 : √2 ≤ 2 := by nlinarith
  have hu' : |u| ≤ √2 ∧ t - u ≤ √2 := by
    rcases le_total 0 t with h0 | h0
    · rw [Set.uIoc_of_le h0] at hu
      rw [abs_of_nonneg h0] at ht
      exact ⟨by rw [abs_of_pos hu.1]; linarith [hu.2], by linarith [hu.1]⟩
    · rw [Set.uIoc_of_ge h0] at hu
      rw [abs_of_nonpos h0] at ht
      exact ⟨by rw [abs_of_nonpos hu.2]; linarith [hu.1], by linarith [hu.1]⟩
  have sq : u ^ 2 ≤ 2 := by rw [← s]; exact sq_le_sq' (abs_le.mp hu'.1).1 (abs_le.mp hu'.1).2
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), P_eval, abs_mul, abs_pow, abs_pow]
  gcongr
  · exact hu'.2
  · exact hu'.1.trans r2
  · rw [abs_le]; constructor <;> nlinarith [sq_nonneg u]

/-- `nt.irrational.root-exponent`, by the proof `nt.irrational.root-exponent.proof`. -/
theorem rootExponent : Irrational (Real.exp √2) := by
  by_contra h
  obtain ⟨a₀, a₁, h0, h1, eq⟩ := equation h
  have a1 : (0 : ℝ) < a₁ := by exact_mod_cast h1
  -- the bound of step 4 tends to `0`
  have lim : Tendsto (fun n : ℕ => 2 * a₁ * √2 * Real.exp √2 * 2 * ((4 : ℝ) ^ n / n !)) atTop (𝓝 0) := by
    simpa using (FloorSemiring.tendsto_pow_div_factorial_atTop (4 : ℝ)).const_mul
      (2 * a₁ * √2 * Real.exp √2 * 2)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (lim.eventually_lt_const one_pos)
  obtain ⟨p, hp, pp⟩ := Nat.exists_infinite_primes (N + a₀.natAbs + 3)
  obtain ⟨J, J0, hJ⟩ := nonzero pp (by omega) a₁ h0 (by rw [Int.abs_eq_natAbs]; omega)
  have f0 : (0 : ℝ) < (p - 1)! := by positivity
  -- `a₁ (I(√2) + I(-√2)) = -J`
  have key : a₁ * ((∫ u in (0 : ℝ)..√2, Real.exp (√2 - u) * aeval u (P p)) +
      ∫ u in (0 : ℝ)..(-√2), Real.exp (-√2 - u) * aeval u (P p)) = -((p - 1)! * J) := by
    rw [integral, integral, ← hJ]
    linear_combination S p 0 * eq
  have b1 := bound p (t := √2) (abs_of_nonneg (Real.sqrt_nonneg 2))
  have b2 := bound p (t := -√2) (by rw [abs_neg, abs_of_nonneg (Real.sqrt_nonneg 2)])
  have small : |(J : ℝ)| < 1 := by
    have n := hN (p - 1) (by omega)
    have e : (2 : ℝ) ^ (p - 1) * 2 ^ p = 2 * 4 ^ (p - 1) := by
      obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
      rw [Nat.add_sub_cancel, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; ring
    rw [e] at b1 b2
    have k := congrArg abs key
    rw [abs_neg, abs_mul, abs_mul, abs_of_pos a1, abs_of_pos f0] at k
    have b := (abs_add_le _ _).trans (add_le_add b1 b2)
    have c : ((p - 1)! : ℝ) * |(J : ℝ)| ≤ (p - 1)! * (2 * a₁ * √2 * Real.exp √2 * 2 * (4 ^ (p - 1) / (p - 1)!)) := by
      rw [← k]
      refine (mul_le_mul_of_nonneg_left b a1.le).trans (le_of_eq ?_)
      field_simp; ring
    exact (le_of_mul_le_mul_left c f0).trans_lt n
  have : |J| < 1 := by exact_mod_cast small
  exact J0 (Int.abs_lt_one_iff.mp this)

end Arche.Lessons.Next.N5Irrational.RootExponent
