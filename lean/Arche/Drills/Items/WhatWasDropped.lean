import Arche.Lessons.ComplexDynamics.Newton
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.WhatWasDropped

/-!
Certificates for the drills of `library/drills/dev.ana.deriv.newton.what-was-dropped.yaml`.

A step for the side of a square of area `A` adds the width `strip A x` to the side `x`. A step of
Newton's method for a real function is `newtonStep`. For the complex polynomial `(z - 1)(z - 5)` the
step `N`, and the coordinate `φ` that is called `w` in the drills, are those of
`Arche.Lessons.ComplexDynamics.Newton`.
-/

open Filter Topology
open Arche.Lessons.ComplexDynamics.Newton (N P φ Run)

/-! ### Strips and corners -/

/-- The width of the strips: the missing area `A - x²`, cut into two strips of length `x`. -/
noncomputable def strip (A x : ℝ) : ℝ := (A - x ^ 2) / (2 * x)

/-- One step for the side of a square of area `A`. -/
noncomputable def sideStep (A x : ℝ) : ℝ := x + strip A x

/-- For `x ≠ 0` the width `strip A x` is the only one for which the two strips hold the missing area,
and after the step the area is `A + h²`. -/
theorem strip_spec (A : ℝ) {x : ℝ} (hx : x ≠ 0) :
    (∀ h : ℝ, 2 * (x * h) = A - x ^ 2 ↔ h = strip A x) ∧
    sideStep A x ^ 2 = A + strip A x ^ 2 := by
  have e : 2 * (x * strip A x) = A - x ^ 2 := by unfold strip; field_simp
  refine ⟨fun h => ⟨fun k => ?_, fun k => k ▸ e⟩, ?_⟩
  · have : x * (h - strip A x) = 0 := by linarith
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hx)
  · unfold sideStep; linear_combination e

/-- Drill `area-ten`. From the side `3` the missing area is `1`, the strips for the area `10` have the
width `1/6`, the new side is `19/6`, and its area is too large by the corner, `1/36`. The numbers `6`
and `36` are the only ones that can stand in the boxes. -/
theorem area_ten :
    (10 - 3 ^ 2 : ℝ) = 1 ∧ (∀ h : ℝ, 2 * (3 * h) = 10 - 3 ^ 2 ↔ h = 1 / 6) ∧
    strip 10 3 = 1 / 6 ∧ sideStep 10 3 = 19 / 6 ∧
    sideStep 10 3 ^ 2 - 10 = strip 10 3 ^ 2 ∧ sideStep 10 3 ^ 2 - 10 = 1 / 36 ∧
    ∀ m n : ℝ, (strip 10 3 = 1 / m ∧ sideStep 10 3 ^ 2 - 10 = 1 / n) ↔ m = 6 ∧ n = 36 := by
  have s : strip 10 3 = 1 / 6 := by norm_num [strip]
  have t : sideStep 10 3 = 19 / 6 := by norm_num [sideStep, s]
  have u : sideStep 10 3 ^ 2 - 10 = 1 / 36 := by rw [t]; norm_num
  refine ⟨by norm_num, fun h => ⟨fun k => by linarith, fun k => by rw [k]; norm_num⟩, s, t,
    by rw [t, s]; norm_num, u, fun m n => ?_⟩
  rw [s, u, one_div, one_div, one_div, one_div, inv_inj, inv_inj, eq_comm, @eq_comm _ 36]

/-- Drill `never-too-small`. From every positive side `x` the area after one step is `2 + h²`, where
`h` is the width of the strips. So it is not less than `2`, and it is `2` only if `h = 0`, which means
that the area was `2` already. The side stays positive, so the same holds after every later step. -/
theorem never_too_small {x : ℝ} (hx : 0 < x) :
    sideStep 2 x ^ 2 = 2 + strip 2 x ^ 2 ∧ ¬ sideStep 2 x ^ 2 < 2 ∧
    (sideStep 2 x ^ 2 = 2 ↔ strip 2 x = 0) ∧ (strip 2 x = 0 ↔ x ^ 2 = 2) ∧
    ∀ n : ℕ, 0 < (sideStep 2)^[n] x ∧ ¬ ((sideStep 2)^[n + 1] x) ^ 2 < 2 := by
  have area {y : ℝ} (hy : 0 < y) : ¬ sideStep 2 y ^ 2 < 2 := by
    rw [(strip_spec 2 hy.ne').2]; nlinarith [sq_nonneg (strip 2 y)]
  have pos {y : ℝ} (hy : 0 < y) : 0 < sideStep 2 y := by
    have : sideStep 2 y = (y ^ 2 + 2) / (2 * y) := by unfold sideStep strip; field_simp; ring
    rw [this]; positivity
  have all (n : ℕ) : 0 < (sideStep 2)^[n] x := by
    induction n with
    | zero => exact hx
    | succ n ih => rw [Function.iterate_succ_apply']; exact pos ih
  have e := (strip_spec 2 hx.ne').2
  refine ⟨e, area hx, ?_, ?_, fun n => ⟨all n, ?_⟩⟩
  · rw [e, add_eq_left, sq_eq_zero_iff]
  · rw [strip, div_eq_zero_iff, or_iff_left (by positivity), sub_eq_zero, eq_comm]
  · rw [Function.iterate_succ_apply']; exact area (all n)

/-- One can be sure that the error after `k` steps is less than `1/10²⁰`: this is so for every
sequence of errors that begins with at most `1/1000` and in which each error `e` is followed by one
of at most `next e`. -/
def Sure (next : ℝ → ℝ) (k : ℕ) : Prop :=
  ∀ e : ℕ → ℝ, (∀ n, 0 ≤ e n) → e 0 ≤ 1 / 1000 → (∀ n, e (n + 1) ≤ next (e n)) →
    e k < 1 / 10 ^ 20

/-- Drill `halving-or-squaring`. If each error is at most half of the one before, one can be sure
after `k` steps exactly if `k ≥ 57`. If it is at most the square of the one before, exactly if
`k ≥ 3`. The hint and the condition `2ᵏ > 10¹⁷` of the explanation are right too, and so are its
four bounds. -/
theorem halving_or_squaring :
    (∀ k, Sure (fun e => e / 2) k ↔ 57 ≤ k) ∧ (∀ k, Sure (fun e => e ^ 2) k ↔ 3 ≤ k) ∧
    ((2 : ℕ) ^ 56 < 10 ^ 17 ∧ (10 : ℕ) ^ 17 < 2 ^ 57) ∧
    (∀ k : ℕ, (1 / 1000 * (1 / 2 ^ k) : ℝ) < 1 / 10 ^ 20 ↔ (10 : ℝ) ^ 17 < 2 ^ k) ∧
    ((1 / 1000 : ℝ) = 1 / 10 ^ 3 ∧ (1 / 10 ^ 3 : ℝ) ^ 2 = 1 / 10 ^ 6 ∧
      (1 / 10 ^ 6 : ℝ) ^ 2 = 1 / 10 ^ 12 ∧ (1 / 10 ^ 12 : ℝ) ^ 2 = 1 / 10 ^ 24) := by
  have crit (k : ℕ) : (1 / 1000 * (1 / 2 ^ k) : ℝ) < 1 / 10 ^ 20 ↔ (10 : ℝ) ^ 17 < 2 ^ k := by
    rw [one_div_mul_one_div, one_div_lt_one_div (by positivity) (by positivity)]
    constructor <;> intro h <;> norm_num at h ⊢ <;> linarith
  refine ⟨fun k => ⟨fun h => ?_, fun h e _ h0 hs => ?_⟩,
    fun k => ⟨fun h => ?_, fun h e hp h0 hs => ?_⟩, by norm_num, crit, by norm_num⟩
  · have := (crit k).1 (h (fun n => 1 / 1000 * (1 / 2 ^ n)) (fun n => by positivity) (by norm_num)
      fun n => le_of_eq (by simp only [pow_succ]; field_simp))
    by_contra hk
    have le : (2 : ℝ) ^ k ≤ 2 ^ 56 := pow_le_pow_right₀ (by norm_num) (by omega)
    have : (10 : ℝ) ^ 17 < 2 ^ 56 := this.trans_le le
    norm_num at this
  · have b (n : ℕ) : e n ≤ 1 / 1000 * (1 / 2 ^ n) := by
      induction n with
      | zero => simpa using h0
      | succ n ih =>
        refine (hs n).trans ((div_le_div_of_nonneg_right ih zero_le_two).trans (le_of_eq ?_))
        rw [pow_succ]; field_simp
    refine (b k).trans_lt ((crit k).2 ?_)
    exact lt_of_lt_of_le (by norm_num) (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h)
  · have := h (fun n => (1 / 1000) ^ 2 ^ n) (fun n => by positivity) (by norm_num)
      fun n => le_of_eq (by simp only [pow_succ (2 : ℕ), pow_mul])
    by_contra hk
    have hk : k < 3 := by omega
    interval_cases k <;> norm_num at this
  · have b (n : ℕ) : e n ≤ (1 / 1000) ^ 2 ^ n := by
      induction n with
      | zero => simpa using h0
      | succ n ih =>
        refine (hs n).trans ((pow_le_pow_left₀ (hp n) ih 2).trans (le_of_eq ?_))
        rw [pow_succ (2 : ℕ), pow_mul]
    have l : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) h
    refine ((b k).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) l)).trans_lt ?_
    norm_num

/-! ### Near in another sense -/

/-- One step for the square root of `2`, on the fractions. -/
def fracStep (x : ℚ) : ℚ := x - (x ^ 2 - 2) / (2 * x)

/-- The numerator, in lowest terms, of "area minus `2`" after `n` steps from the side `5`. -/
def numer (n : ℕ) : ℤ := ((fracStep^[n] 5) ^ 2 - 2).num

/-- A step takes `a/b` to `(a² + 2b²)/(2ab)`, and squares the number `a² - 2b²`. -/
theorem fracStep_div {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) :
    fracStep (a / b) = ((a ^ 2 + 2 * b ^ 2 : ℤ) : ℚ) / ((2 * a * b : ℤ) : ℚ) ∧
    (a ^ 2 + 2 * b ^ 2) ^ 2 - 2 * (2 * a * b) ^ 2 = (a ^ 2 - 2 * b ^ 2) ^ 2 := by
  have ha' : (a : ℚ) ≠ 0 := by exact_mod_cast ha
  have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  refine ⟨?_, by ring⟩
  unfold fracStep
  push_cast
  field_simp
  ring

/-- From the side `5` the numerators are `23, 23², 23⁴, …`. -/
theorem numer_eq (n : ℕ) : numer n = 23 ^ 2 ^ n := by
  have all : ∃ a b : ℤ, 0 < a ∧ 0 < b ∧ IsCoprime a 2 ∧ IsCoprime a b ∧
      fracStep^[n] 5 = a / b ∧ a ^ 2 - 2 * b ^ 2 = 23 ^ 2 ^ n := by
    induction n with
    | zero => exact ⟨5, 1, by norm_num, by norm_num, by norm_num, isCoprime_one_right, by norm_num,
        by norm_num⟩
    | succ n ih =>
      obtain ⟨a, b, ha, hb, h2, hc, e, k⟩ := ih
      obtain ⟨s, t⟩ := fracStep_div ha.ne' hb.ne'
      have c2 : IsCoprime (a ^ 2 + 2 * b ^ 2) 2 := (h2.pow_left (m := 2)).add_mul_left_left _
      have ca : IsCoprime (a ^ 2 + 2 * b ^ 2) a := by
        have : IsCoprime (2 * b ^ 2) a := (h2.mul_right (hc.pow_right (n := 2))).symm
        have := this.add_mul_left_left a
        rwa [show 2 * b ^ 2 + a * a = a ^ 2 + 2 * b ^ 2 by ring] at this
      have cb : IsCoprime (a ^ 2 + 2 * b ^ 2) b := by
        have := (hc.pow_left (m := 2)).add_mul_left_left (2 * b)
        rwa [show a ^ 2 + b * (2 * b) = a ^ 2 + 2 * b ^ 2 by ring] at this
      refine ⟨a ^ 2 + 2 * b ^ 2, 2 * a * b, by positivity, by positivity, c2,
        (c2.mul_right ca).mul_right cb, ?_, ?_⟩
      · rw [Function.iterate_succ_apply', e, s]
      · rw [t, k, ← pow_mul, pow_succ]
  obtain ⟨a, b, -, hb, -, hc, e, k⟩ := all
  have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  have q : (fracStep^[n] 5) ^ 2 - 2 = ((a ^ 2 - 2 * b ^ 2 : ℤ) : ℚ) / ((b ^ 2 : ℤ) : ℚ) := by
    rw [e]; push_cast; field_simp
  have c : IsCoprime (a ^ 2 - 2 * b ^ 2) (b ^ 2) := by
    have := (hc.pow (m := 2) (n := 2)).add_mul_left_left (-2)
    rwa [show a ^ 2 + b ^ 2 * -2 = a ^ 2 - 2 * b ^ 2 by ring] at this
  rw [numer, q, Rat.num_div_eq_of_coprime (by positivity) (Int.isCoprime_iff_gcd_eq_one.1 c), k]

/-- Drill `from-five`. `5² - 2 = 23`, and after `n` steps the numerator of "area minus `2`" is
`23^(2ⁿ)`. So among all primes only `23` has the property that every power of it divides the
numerators from some step on, and no other prime divides any of them; in particular not `2`, `5` or
`7`. -/
theorem from_five :
    (5 ^ 2 - 2 : ℤ) = 23 ∧ (∀ n, numer n = 23 ^ 2 ^ n) ∧ (∀ n, numer (n + 1) = numer n ^ 2) ∧
    (∀ p : ℕ, p.Prime →
      ((∀ m : ℕ, ∃ n₀, ∀ n ≥ n₀, (p : ℤ) ^ m ∣ numer n) ↔ p = 23) ∧
      ((∃ n, (p : ℤ) ∣ numer n) ↔ p = 23)) ∧
    ∀ p ∈ ({2, 5, 7} : Set ℕ), ∀ n, ¬ (p : ℤ) ∣ numer n := by
  have only {p : ℕ} (hp : p.Prime) {n : ℕ} (h : (p : ℤ) ∣ numer n) : p = 23 := by
    rw [numer_eq] at h
    have h : p ∣ 23 ^ 2 ^ n := by exact_mod_cast h
    exact (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 (hp.dvd_of_dvd_pow h)
  refine ⟨by norm_num, numer_eq, fun n => ?_, fun p hp => ⟨⟨fun h => ?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩
  · rw [numer_eq, numer_eq, ← pow_mul, pow_succ]
  · obtain ⟨n, hn⟩ := h 1
    exact only hp (by simpa using hn n le_rfl)
  · rintro rfl m
    refine ⟨m, fun n hn => ?_⟩
    rw [numer_eq]
    exact pow_dvd_pow _ (hn.trans n.lt_two_pow_self.le)
  · rintro ⟨n, h⟩
    exact only hp h
  · rintro rfl
    exact ⟨0, by rw [numer_eq]; norm_num⟩
  · rintro p (rfl | rfl | rfl) n h
    · exact absurd (only (by norm_num) h) (by norm_num)
    · exact absurd (only (by norm_num) h) (by norm_num)
    · exact absurd (only (by norm_num) h) (by norm_num)

/-- Drill `third-digit`. `10²` leaves the remainder `2` modulo `49`. For every integer `t` the number
`(10 + 49t)² - 2` is divisible by `343` exactly if `2 + 20t` is divisible by `7`, and exactly if
`2 - t` is. Among `0, …, 6` this is only `t = 2`, and `108² - 2 = 34 · 343`. -/
theorem third_digit :
    (10 ^ 2 % 49 : ℤ) = 2 ∧
    (∀ t : ℤ, (10 + 49 * t) ^ 2 - 2 = 98 + 980 * t + 49 ^ 2 * t ^ 2) ∧ (343 : ℤ) ∣ 49 ^ 2 ∧
    (∀ t : ℤ, (343 ∣ (10 + 49 * t) ^ 2 - 2 ↔ 7 ∣ 2 + 20 * t) ∧
      (7 ∣ 2 + 20 * t ↔ 7 ∣ 2 - t)) ∧
    (∀ t : ℤ, 0 ≤ t → t ≤ 6 → (7 ^ 3 ∣ (10 + 49 * t) ^ 2 - 2 ↔ t = 2)) ∧
    (10 + 49 * 2 : ℤ) = 108 ∧ (108 ^ 2 - 2 : ℤ) = 11662 ∧ (11662 : ℤ) = 34 * 343 := by
  have e (t : ℤ) : (10 + 49 * t) ^ 2 - 2 = 49 * (2 + 20 * t) + 343 * (7 * t ^ 2) := by ring
  have k (t : ℤ) : 343 ∣ (10 + 49 * t) ^ 2 - 2 ↔ 7 ∣ 2 + 20 * t := by
    rw [e]; generalize 7 * t ^ 2 = s; omega
  refine ⟨by norm_num, fun t => by ring, by norm_num, fun t => ⟨k t, by omega⟩, fun t h0 h6 => ?_,
    by norm_num, by norm_num, by norm_num⟩
  rw [show (7 : ℤ) ^ 3 = 343 by norm_num, k]
  omega

/-! ### Good and bad starts -/

/-- One step of Newton's method for a real function. It is meant for `f'(x) ≠ 0`. -/
noncomputable def newtonStep (f : ℝ → ℝ) (x : ℝ) : ℝ := x - f x / deriv f x

/-- The polynomial `x³ + x - 3`. -/
def cubic (x : ℝ) : ℝ := x ^ 3 + x - 3

/-- Drill `a-cubic`. `f(1) = -1`, `f'(1) = 4`, the correction is `1/4`, and the value after the step
is `13/64`, which is `3h² + h³`. The numbers `4` and `13` are the only ones that can stand in the
boxes. The value is not the square of the correction. -/
theorem a_cubic :
    cubic 1 = -1 ∧ deriv cubic 1 = 4 ∧ newtonStep cubic 1 = 1 + 1 / 4 ∧
    (∀ h : ℝ, cubic (1 + h) = -1 + 4 * h + 3 * h ^ 2 + h ^ 3) ∧
    cubic (1 + 1 / 4) = 3 / 16 + 1 / 64 ∧ cubic (newtonStep cubic 1) = 13 / 64 ∧
    (∀ m n : ℝ, (newtonStep cubic 1 = 1 + 1 / m ∧ cubic (1 + 1 / m) = n / 64) ↔ m = 4 ∧ n = 13) ∧
    cubic (newtonStep cubic 1) ≠ (1 / 4) ^ 2 := by
  have d : deriv cubic 1 = 4 := by
    have h := (((hasDerivAt_id (1 : ℝ)).pow 3).add (hasDerivAt_id 1)).sub_const 3
    have h : HasDerivAt cubic _ 1 := h
    rw [h.deriv]; norm_num
  have v : cubic 1 = -1 := by norm_num [cubic]
  have s : newtonStep cubic 1 = 1 + 1 / 4 := by rw [newtonStep, d, v]; norm_num
  have w : cubic (1 + 1 / 4) = 13 / 64 := by norm_num [cubic]
  refine ⟨v, d, s, fun h => by unfold cubic; ring, by rw [w]; norm_num, by rw [s, w],
    fun m n => ⟨?_, ?_⟩, by rw [s, w]; norm_num⟩
  · rintro ⟨h, k⟩
    rw [s, add_right_inj, one_div, one_div, inv_inj] at h
    subst h
    rw [w] at k
    exact ⟨rfl, by linarith⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨s, w⟩

/-- The polynomial `(x - 1)²`. -/
def double (x : ℝ) : ℝ := (x - 1) ^ 2

/-- Drill `double-zero`. For `f(x) = (x - 1)²` a step from any `x ≠ 1` halves the distance from `1`.
It never leaves it as it is, and it squares it only if it is `1/2`; nor is there near `1` any bound
by a constant times the square. From `2` one comes to `3/2`. The reason of the explanation: `f'(1)`
is `0`, the number `r` in `f(x + h) = f(x) + f'(x)h + rh²` is `1`, and `r/f'(x) = 1/(2(x - 1))` is not
bounded near `1`. -/
theorem double_zero :
    (∀ x, x ≠ 1 → deriv double x ≠ 0 ∧ newtonStep double x = x - 1 / 2 * (x - 1) ∧
      |newtonStep double x - 1| = |x - 1| / 2 ∧ |newtonStep double x - 1| ≠ |x - 1| ∧
      (|newtonStep double x - 1| = |x - 1| ^ 2 ↔ |x - 1| = 1 / 2)) ∧
    (∀ K δ : ℝ, 0 < δ → ∃ x, 0 < |x - 1| ∧ |x - 1| < δ ∧
      K * |x - 1| ^ 2 < |newtonStep double x - 1| ∧ K < |1 / deriv double x|) ∧
    newtonStep double 2 = 3 / 2 ∧ (∀ x, deriv double x = 2 * (x - 1)) ∧ deriv double 1 = 0 ∧
    ∀ x h : ℝ, double (x + h) = double x + deriv double x * h + 1 * h ^ 2 := by
  have d (x : ℝ) : deriv double x = 2 * (x - 1) := by
    have h : HasDerivAt double _ x := ((hasDerivAt_id x).sub_const 1).pow 2
    rw [h.deriv]; simp
  have s {x : ℝ} (hx : x ≠ 1) : newtonStep double x = x - 1 / 2 * (x - 1) := by
    have := sub_ne_zero.2 hx
    rw [newtonStep, d, double]; field_simp
  have a {x : ℝ} (hx : x ≠ 1) : |newtonStep double x - 1| = |x - 1| / 2 := by
    rw [s hx, show x - 1 / 2 * (x - 1) - 1 = (x - 1) / 2 by ring, abs_div, abs_two]
  refine ⟨fun x hx => ?_, fun K δ hδ => ?_, by rw [s (by norm_num)]; norm_num, d, by rw [d]; simp,
    fun x h => by rw [d]; unfold double; ring⟩
  · have p := abs_pos.2 (sub_ne_zero.2 hx)
    refine ⟨by rw [d]; exact mul_ne_zero two_ne_zero (sub_ne_zero.2 hx), s hx, a hx,
      by rw [a hx]; linarith, ?_⟩
    rw [a hx]
    constructor <;> intro h
    · have : |x - 1| * (|x - 1| - 1 / 2) = 0 := by linarith
      linarith [(mul_eq_zero.1 this).resolve_left p.ne']
    · rw [h]; norm_num
  · let c := min (δ / 2) (1 / (2 * (|K| + 1)))
    have hc : 0 < c := by positivity
    have c1 : c ≤ δ / 2 := min_le_left _ _
    have c2 : c * (2 * (|K| + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    have hK := le_abs_self K
    have small : K * c < 1 / 2 := by nlinarith
    have e : |(1 + c) - 1| = c := by rw [add_sub_cancel_left, abs_of_pos hc]
    refine ⟨1 + c, by rwa [e], by rw [e]; linarith, ?_, ?_⟩
    · rw [a (by linarith), e]; nlinarith
    · rw [d, abs_div, abs_mul, e, abs_one, abs_two, lt_div_iff₀ (by positivity)]
      linarith

/-- The assumption of the drill `squares-are-smaller`: `N x` is the point that follows `x`, and
`|N x - z| ≤ K |x - z|²` for every `x` at a distance of at most `1/2` from `z`. -/
def SquareBound (N : ℝ → ℝ) (K z : ℝ) : Prop :=
  ∀ x, |x - z| ≤ 1 / 2 → |N x - z| ≤ K * |x - z| ^ 2

/-- Drill `squares-are-smaller`. The first and the second line follow from the assumption, and the
fourth would follow from the third. The third does not follow: for `N x = 4x²`, `z = 0` and `K = 4`
the assumption holds, but `1/2` goes to `1`, which is farther away and outside the interval. Exactly
for the distances with `K |x - z| < 1` the assumption makes sure that the new distance is smaller, and
a walk that begins there stays inside. This is not necessary for a single walk: for `N x = 0` and
`K = 4` the new distance from `1/2` is smaller, although `K |x - z| = 2`. -/
theorem squares_are_smaller :
    (∀ x z : ℝ, 0 < |x - z| → |x - z| ≤ 1 / 2 → |x - z| ^ 2 ≤ 1 / 2 * |x - z|) ∧
    (∀ N K z, SquareBound N K z → ∀ x, 0 < |x - z| → |x - z| ≤ 1 / 2 →
      |N x - z| ≤ 1 / 2 * K * |x - z|) ∧
    (∃ N K z, SquareBound N K z ∧ ∃ x, 0 < |x - z| ∧ |x - z| ≤ 1 / 2 ∧
      ¬ |N x - z| < |x - z| ∧ ¬ |N x - z| ≤ 1 / 2) ∧
    (∀ x x' z : ℝ, |x - z| ≤ 1 / 2 → |x' - z| < |x - z| → |x' - z| ≤ 1 / 2) ∧
    (∀ K x z : ℝ, 0 < |x - z| → |x - z| ≤ 1 / 2 →
      ((∀ N, SquareBound N K z → |N x - z| < |x - z|) ↔ K * |x - z| < 1)) ∧
    (∀ N K z, SquareBound N K z → ∀ x, |x - z| ≤ 1 / 2 → K * |x - z| < 1 →
      ∀ n : ℕ, |N^[n] x - z| ≤ 1 / 2) ∧
    (∃ N K z, SquareBound N K z ∧ ∃ x, 0 < |x - z| ∧ |x - z| ≤ 1 / 2 ∧ ¬ K * |x - z| < 1 ∧
      |N x - z| < |x - z|) := by
  have nonneg {N : ℝ → ℝ} {K z : ℝ} (h : SquareBound N K z) : 0 ≤ K := by
    have e : |z + 1 / 2 - z| = 1 / 2 := by rw [add_sub_cancel_left]; norm_num
    have := (abs_nonneg _).trans (h (z + 1 / 2) e.le)
    rw [e] at this
    linarith
  have one (x z : ℝ) (_ : 0 < |x - z|) (h : |x - z| ≤ 1 / 2) : |x - z| ^ 2 ≤ 1 / 2 * |x - z| := by
    nlinarith
  refine ⟨one, fun N K z hN x p h => ?_, ⟨fun x => 4 * x ^ 2, 4, 0, fun x _ => ?_, 1 / 2, ?_⟩,
    fun x x' z h k => k.le.trans h, fun K x z p h => ⟨fun H => ?_, fun k N hN => ?_⟩,
    fun N K z hN x h k n => ?_, ⟨fun _ => 0, 4, 0, fun x _ => ?_, 1 / 2, ?_⟩⟩
  · have := mul_le_mul_of_nonneg_left (one x z p h) (nonneg hN)
    linarith [hN x h]
  · simp [abs_mul]
  · norm_num
  · rcases lt_or_ge K 0 with hK | hK
    · nlinarith
    · have := H (fun y => z + K * (y - z) ^ 2) fun y _ => by
        simp only [add_sub_cancel_left, abs_mul, abs_of_nonneg hK, abs_pow, le_refl]
      simp only [add_sub_cancel_left, abs_mul, abs_of_nonneg hK, abs_pow] at this
      by_contra hk
      nlinarith
  · have := hN x h
    nlinarith
  · refine le_trans ?_ h
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have b := hN _ (ih.trans h)
      have q := abs_nonneg (N^[n] x - z)
      have k' : K * |N^[n] x - z| ≤ 1 := (mul_le_mul_of_nonneg_left ih (nonneg hN)).trans k.le
      nlinarith
  · simp only [sub_zero, abs_zero]; positivity
  · norm_num

/-! ### One test -/

/-- Drill `how-many-roots`. Modulo `7³` there are two solutions of `x² = 2`, modulo `5³` none, and
modulo `5³` there are three solutions of `x³ = x`. The remainders of the explanation: the squares
modulo `7` are `0, 1, 2, 4`, and exactly `3` and `4` have the square `2`, with slopes `2x` that are not
`0`; the squares modulo `5` are `0, 1, 4`; the roots of `x³ - x` modulo `5` are `0, 1, 4` with the
slopes `4, 2, 2`. Each of these roots continues in exactly one way modulo the third power. -/
theorem how_many_roots :
    (Finset.univ.filter fun x : ZMod (7 ^ 3) => x ^ 2 = 2).card = 2 ∧
    (Finset.univ.filter fun x : ZMod (5 ^ 3) => x ^ 2 = 2).card = 0 ∧
    (Finset.univ.filter fun x : ZMod (5 ^ 3) => x ^ 3 = x).card = 3 ∧
    (Finset.univ.image fun x : ZMod 7 => x ^ 2) = {0, 1, 2, 4} ∧
    (∀ x : ZMod 7, x ^ 2 = 2 ↔ x = 3 ∨ x = 4) ∧ (∀ x : ZMod 7, x ^ 2 = 2 → 2 * x ≠ 0) ∧
    (Finset.univ.image fun x : ZMod 5 => x ^ 2) = {0, 1, 4} ∧
    (∀ x : ZMod 5, x ^ 3 - x = 0 ↔ x = 0 ∨ x = 1 ∨ x = 4) ∧
    ((3 * 0 ^ 2 - 1 : ZMod 5) = 4 ∧ (3 * 1 ^ 2 - 1 : ZMod 5) = 2 ∧ (3 * 4 ^ 2 - 1 : ZMod 5) = 2) ∧
    (∀ r : ZMod 7, r ^ 2 = 2 →
      (Finset.univ.filter fun x : ZMod (7 ^ 3) => x ^ 2 = 2 ∧ (x.val : ZMod 7) = r).card = 1) ∧
    ∀ r : ZMod 5, r ^ 3 = r →
      (Finset.univ.filter fun x : ZMod (5 ^ 3) => x ^ 3 = x ∧ (x.val : ZMod 5) = r).card = 1 := by
  decide +kernel

/-- Drill `two-is-different`. `0` is a root of `x² - 2` modulo `2`, but no integer is a root modulo
`4`, because a square leaves the remainder `0` or `1`, and both occur. The slope of `x² - 2` is `2x`,
which is divisible by `2` for every integer `x`. -/
theorem two_is_different :
    (2 : ℤ) ∣ 0 ^ 2 - 2 ∧ (¬ ∃ x : ℤ, 4 ∣ x ^ 2 - 2) ∧
    (∀ x : ℤ, x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1) ∧ ((0 : ℤ) ^ 2 % 4 = 0 ∧ (1 : ℤ) ^ 2 % 4 = 1) ∧
    ∀ x : ℤ, (Polynomial.X ^ 2 - 2 : Polynomial ℤ).derivative.eval x = 2 * x ∧ 2 ∣ 2 * x := by
  have sq (x : ℤ) : x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1 := by
    rcases Int.even_or_odd' x with ⟨k, rfl | rfl⟩
    · left; ring_nf; omega
    · right; ring_nf; omega
  refine ⟨by norm_num, ?_, sq, by norm_num, fun x => ⟨by simp, dvd_mul_right _ _⟩⟩
  rintro ⟨x, h⟩
  have := sq x
  omega

/-! ### Follow the coordinate -/

/-- The walk of Newton's method for `(z - a)(z - b)` from the start `s`. It breaks off if it reaches
the point `(a + b)/2`, where the slope is `0`; the values after that carry no information. -/
noncomputable def walk (a b s : ℂ) (n : ℕ) : ℂ := (N a b)^[n] s

theorem walk_run (a b s : ℂ) : Run a b (walk a b s) := fun _ _ => Function.iterate_succ_apply' _ _ _

/-- The walk never breaks off, and it goes to `w`. -/
def GoesTo (a b s w : ℂ) : Prop :=
  (∀ n, walk a b s n ≠ (a + b) / 2) ∧ Tendsto (walk a b s) atTop (𝓝 w)

/-- Nearer to `1` than to `5` means a real part less than `3`. -/
theorem nearer (s : ℂ) :
    (‖s - 1‖ < ‖s - 5‖ ↔ s.re < 3) ∧ (‖s - 5‖ < ‖s - 1‖ ↔ 3 < s.re) ∧
    (‖s - 1‖ = ‖s - 5‖ ↔ s.re = 3) := by
  have e : ‖s - 5‖ ^ 2 - ‖s - 1‖ ^ 2 = 8 * (3 - s.re) := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp
    ring
  have p := norm_nonneg (s - 1)
  have q := norm_nonneg (s - 5)
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · nlinarith
  · exact lt_of_pow_lt_pow_left₀ 2 q (by linarith)
  · nlinarith
  · exact lt_of_pow_lt_pow_left₀ 2 p (by linarith)
  · rw [h] at e; linarith
  · exact (pow_left_inj₀ p q two_ne_zero).1 (by rw [h] at e; linarith)

/-- The walk from `3 - i` stays at points `3 + iu/v` with `u` odd, so it never reaches `3`. -/
theorem three_sub_I (n : ℕ) : walk 1 5 (3 - Complex.I) n ≠ (1 + 5) / 2 := by
  have all : ∃ u v : ℤ, Odd u ∧ v ≠ 0 ∧
      walk 1 5 (3 - Complex.I) n = 3 + (u : ℂ) / v * Complex.I := by
    induction n with
    | zero => exact ⟨-1, 1, by decide, one_ne_zero, by simp [walk, sub_eq_add_neg]⟩
    | succ n ih =>
      obtain ⟨u, v, hu, hv, e⟩ := ih
      have hu0 : u ≠ 0 := by rintro rfl; exact absurd hu (by decide)
      have hu' : (u : ℂ) ≠ 0 := by exact_mod_cast hu0
      have hv' : (v : ℂ) ≠ 0 := by exact_mod_cast hv
      have m : (3 + (u : ℂ) / v * Complex.I) ≠ (1 + 5) / 2 := by
        intro h
        have : (u : ℂ) / v * Complex.I = 0 := by linear_combination h
        exact mul_ne_zero (div_ne_zero hu' hv') Complex.I_ne_zero this
      refine ⟨u ^ 2 - 4 * v ^ 2, 2 * u * v, ?_, by simp [hu0, hv], ?_⟩
      · exact (hu.pow).sub_even ⟨2 * v ^ 2, by ring⟩
      · rw [walk, Function.iterate_succ_apply', ← walk, e,
          Lessons.ComplexDynamics.Newton.formula m,
          div_eq_iff (Lessons.ComplexDynamics.Newton.denominator m)]
        push_cast
        field_simp
        ring_nf
        simp only [Complex.I_sq]
        ring
  obtain ⟨u, v, hu, hv, e⟩ := all
  have hu0 : (u : ℂ) ≠ 0 := by
    intro h
    have : u = 0 := by exact_mod_cast h
    rw [this] at hu
    exact absurd hu (by decide)
  rw [e]
  intro h
  have : (u : ℂ) / v * Complex.I = 0 := by linear_combination h
  exact mul_ne_zero (div_ne_zero hu0 (by exact_mod_cast hv)) Complex.I_ne_zero this

/-- Drill `goes-to-one`. For Newton's method for `(z - 1)(z - 5)` the walk from a complex start goes
to `1` exactly if the start is nearer to `1`, that is, if its real part is less than `3`, and to `5`
exactly if it is nearer to `5`. So the walks from `2` and `2 + 100i` go to `1`, the walk from `4` goes
to `5` and not to `1`, and the walk from `3 - i`, which is equally far from both, does not go to `1`: it
never breaks off, and it has no limit at all. -/
theorem goes_to_one :
    (∀ s, GoesTo 1 5 s 1 ↔ ‖s - 1‖ < ‖s - 5‖) ∧ (∀ s, GoesTo 1 5 s 5 ↔ ‖s - 5‖ < ‖s - 1‖) ∧
    (∀ s : ℂ, ‖s - 1‖ = ‖s - 5‖ ↔ s.re = 3) ∧
    (∀ s : ℂ, s.re = 3 → (∃ n, walk 1 5 s n = (1 + 5) / 2) ∨
      ¬ ∃ w, Tendsto (walk 1 5 s) atTop (𝓝 w)) ∧
    GoesTo 1 5 2 1 ∧ (¬ GoesTo 1 5 4 1 ∧ GoesTo 1 5 4 5) ∧ GoesTo 1 5 (2 + 100 * Complex.I) 1 ∧
    (¬ GoesTo 1 5 (3 - Complex.I) 1 ∧ (∀ n, walk 1 5 (3 - Complex.I) n ≠ (1 + 5) / 2) ∧
      ¬ ∃ w, Tendsto (walk 1 5 (3 - Complex.I)) atTop (𝓝 w)) := by
  have ne : (1 : ℂ) ≠ 5 := by norm_num
  have main (s : ℂ) := (Lessons.ComplexDynamics.Newton.newton ne).2 _ (walk_run 1 5 s)
  have to1 (s : ℂ) (h : ‖s - 1‖ < ‖s - 5‖) : GoesTo 1 5 s 1 := (main s).1 h
  have to5 (s : ℂ) (h : ‖s - 5‖ < ‖s - 1‖) : GoesTo 1 5 s 5 := (main s).2.1 h
  have mid (s : ℂ) (h : ‖s - 1‖ = ‖s - 5‖) (d : ∀ n, walk 1 5 s n ≠ (1 + 5) / 2) :
      ¬ ∃ w, Tendsto (walk 1 5 s) atTop (𝓝 w) := ((main s).2.2 h).2 d
  have iff1 (s : ℂ) : GoesTo 1 5 s 1 ↔ ‖s - 1‖ < ‖s - 5‖ := by
    refine ⟨fun h => ?_, to1 s⟩
    rcases lt_trichotomy ‖s - 1‖ ‖s - 5‖ with k | k | k
    · exact k
    · exact absurd ⟨1, h.2⟩ (mid s k h.1)
    · exact absurd (tendsto_nhds_unique h.2 (to5 s k).2) ne
  have iff5 (s : ℂ) : GoesTo 1 5 s 5 ↔ ‖s - 5‖ < ‖s - 1‖ := by
    refine ⟨fun h => ?_, to5 s⟩
    rcases lt_trichotomy ‖s - 1‖ ‖s - 5‖ with k | k | k
    · exact absurd (tendsto_nhds_unique (to1 s k).2 h.2) ne
    · exact absurd ⟨5, h.2⟩ (mid s k h.1)
    · exact k
  refine ⟨iff1, iff5, fun s => (nearer s).2.2, fun s h => ?_, ?_, ⟨?_, ?_⟩, ?_, ?_, three_sub_I, ?_⟩
  · by_cases d : ∀ n, walk 1 5 s n ≠ (1 + 5) / 2
    · exact Or.inr (mid s ((nearer s).2.2.2 h) d)
    · push Not at d
      exact Or.inl d
  · rw [iff1, (nearer _).1]; norm_num
  · rw [iff1, (nearer _).1]; norm_num
  · rw [iff5, (nearer _).2.1]; norm_num
  · rw [iff1, (nearer _).1]; norm_num
  · rw [iff1, (nearer _).1]; norm_num
  · exact mid _ ((nearer _).2.2.2 (by norm_num)) three_sub_I

/-- The complex number with the absolute value `1` and the angle `d` degrees. -/
noncomputable def cis (d : ℤ) : ℂ := Complex.exp (((d * (Real.pi / 180) : ℝ) : ℂ) * Complex.I)

theorem norm_cis (d : ℤ) : ‖cis d‖ = 1 := Complex.norm_exp_ofReal_mul_I _

/-- Two angles in whole degrees belong to the same number exactly if they differ by a multiple of
`360`. -/
theorem cis_eq_iff (c d : ℤ) : cis c = cis d ↔ c ≡ d [ZMOD 360] := by
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [cis, cis, Complex.exp_eq_exp_iff_exists_int, Int.modEq_comm, Int.modEq_iff_dvd]
  refine exists_congr fun n => ⟨fun h => ?_, fun h => ?_⟩
  · have : ((c - d - 360 * n : ℤ) : ℂ) * (Real.pi * Complex.I) = 0 := by
      push_cast at h ⊢; linear_combination 180 * h
    have := (mul_eq_zero.1 this).resolve_right (mul_ne_zero hp Complex.I_ne_zero)
    have : c - d - 360 * n = 0 := by exact_mod_cast this
    linarith
  · have h : (c : ℂ) - d = 360 * n := by exact_mod_cast h
    push_cast
    linear_combination (Real.pi / 180 * Complex.I : ℂ) * h

/-- Squaring doubles the angle. -/
theorem cis_sq (d : ℤ) : cis d ^ 2 = cis (2 * d) := by
  rw [cis, cis, ← Complex.exp_natCast_mul]
  congr 1
  push_cast
  ring

/-- The angle `180°` belongs to `-1`. -/
theorem cis_half : cis 180 = -1 := by
  rw [cis, ← Complex.exp_pi_mul_I]
  congr 2
  push_cast
  ring

/-- Drill `double-the-angle`. Let `a ≠ b`, and let a walk of Newton's method for `(z - a)(z - b)`
begin where `w = (z - a)/(z - b)` has the absolute value `1` and the angle `40°`. There is such a
start, and it is equally far from `a` and `b`. The walk never breaks off, and after `n` steps `w` has the
angle `40 · 2ⁿ` degrees. Among the numbers from `0` to `359` only `80`, `320` and `280` are the
angles after `1`, `3` and `4` steps. -/
theorem double_the_angle {a b : ℂ} (hab : a ≠ b) :
    (∃ s, φ a b s = cis 40) ∧
    ∀ s, φ a b s = cis 40 →
      ‖s - a‖ = ‖s - b‖ ∧ (∀ n, walk a b s n ≠ (a + b) / 2) ∧
      (∀ n, φ a b (walk a b s n) = cis (40 * 2 ^ n)) ∧
      ∀ m : ℤ, 0 ≤ m → m ≤ 359 →
        (φ a b (walk a b s 1) = cis m ↔ m = 80) ∧ (φ a b (walk a b s 3) = cis m ↔ m = 320) ∧
        (φ a b (walk a b s 4) = cis m ↔ m = 280) := by
  have notOne : cis 40 ≠ 1 := by
    have h0 : cis 0 = 1 := by simp [cis]
    rw [← h0, Ne, cis_eq_iff]; decide
  have mid {z : ℂ} {n : ℕ} (h : φ a b z = cis (40 * 2 ^ n)) : z ≠ (a + b) / 2 := by
    rintro rfl
    rw [Lessons.ComplexDynamics.Newton.middle hab, ← cis_half, cis_eq_iff,
      Int.modEq_iff_dvd] at h
    have h3 : (3 : ℤ) ∣ 2 ^ n := by generalize (2 : ℤ) ^ n = k at h ⊢; omega
    exact absurd (Int.prime_three.dvd_of_dvd_pow h3) (by norm_num)
  refine ⟨⟨(a - b * cis 40) / (1 - cis 40), ?_⟩, fun s hs => ?_⟩
  · have h1 : 1 - cis 40 ≠ 0 := sub_ne_zero.2 notOne.symm
    have h2 : a - b ≠ 0 := sub_ne_zero.2 hab
    have ea : (a - b * cis 40) / (1 - cis 40) - a = cis 40 * (a - b) / (1 - cis 40) := by
      field_simp; ring
    have eb : (a - b * cis 40) / (1 - cis 40) - b = (a - b) / (1 - cis 40) := by
      field_simp; ring
    rw [φ, ea, eb, div_div_div_cancel_right₀ h1, mul_div_cancel_right₀ _ h2]
  have hb : s ≠ b := by
    rintro rfl
    have := norm_cis 40
    rw [← hs, φ, sub_self, div_zero, norm_zero] at this
    exact zero_ne_one this
  have all (n : ℕ) : φ a b (walk a b s n) = cis (40 * 2 ^ n) := by
    induction n with
    | zero => simpa [walk] using hs
    | succ n ih =>
      rw [walk, Function.iterate_succ_apply', ← walk,
        Lessons.ComplexDynamics.Newton.squares (mid ih), ih, cis_sq]
      congr 1; ring
  refine ⟨(Lessons.ComplexDynamics.Newton.onLine hab).2 ⟨hb, by rw [hs, norm_cis]⟩,
    fun n => mid (all n), all, fun m h0 h1 => ?_⟩
  rw [all, all, all, cis_eq_iff, cis_eq_iff, cis_eq_iff]
  simp only [Int.ModEq]
  omega

end Arche.Drills.Items.WhatWasDropped
