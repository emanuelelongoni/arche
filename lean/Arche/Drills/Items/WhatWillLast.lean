import Arche.Lessons.Padic.Expansion
import Arche.Lessons.Padic.Squares

set_option autoImplicit false

namespace Arche.Drills.Items.WhatWillLast

/-!
Certificates for the drills of `library/drills/dev.nt.padic.hensel.what-will-last.yaml`.

`ℚ_[p]` and `ℤ_[p]` are Mathlib's `p`-adic numbers and `p`-adic integers, and `‖x‖` is `|x|_p`.
`Expansion.val d` is the sum of all `d i * p ^ i`, so `d 0` is the last digit of this number.
-/

open Polynomial Arche.Lessons.Padic

/-! ### Sizes of integers -/

/-- If `p` divides the integer `m` exactly `k` times, then `|m|_p = p⁻ᵏ`. -/
theorem size {p : ℕ} [hp : Fact p.Prime] (m u : ℤ) (k : ℕ) (hm : m = (p : ℤ) ^ k * u)
    (hu : ¬ (p : ℤ) ∣ u) : ‖(m : ℚ_[p])‖ = (1 / p : ℝ) ^ k := by
  have h1 : ‖(u : ℚ_[p])‖ = 1 :=
    le_antisymm (Padic.norm_int_le_one u)
      (not_lt.1 fun h => hu ((Padic.norm_intCast_lt_one_iff).1 h))
  rw [hm]
  push_cast
  rw [norm_mul, h1, norm_pow, Padic.norm_p, mul_one, one_div]

/-- The condition of the first drill: `|f(a)|_p < |f'(a)|_p²`. -/
def GoodStart (p : ℕ) [Fact p.Prime] (f : ℤ[X]) (a : ℤ) : Prop :=
  ‖((f.eval a : ℤ) : ℚ_[p])‖ < ‖((f.derivative.eval a : ℤ) : ℚ_[p])‖ ^ 2

/-- `p` divides the integer `m` exactly `k` times. -/
def Times (p : ℕ) (m : ℤ) (k : ℕ) : Prop := (p : ℤ) ^ k ∣ m ∧ ¬ (p : ℤ) ^ (k + 1) ∣ m

/-- The size of an integer from the number of times that `p` divides it. -/
theorem Times.size {p : ℕ} [hp : Fact p.Prime] {m : ℤ} {k : ℕ} (h : Times p m k) :
    ‖(m : ℚ_[p])‖ = (1 / p : ℝ) ^ k := by
  obtain ⟨⟨u, hu⟩, h2⟩ := h
  refine WhatWillLast.size m u k hu fun hd => h2 ?_
  rw [hu, pow_succ]
  exact mul_dvd_mul_left _ hd

/-- The rule in the note: the start is good exactly when `p` divides the value more than twice as often
as the slope. -/
theorem good_iff {p : ℕ} [hp : Fact p.Prime] {f : ℤ[X]} {a : ℤ} {m n : ℕ}
    (hv : Times p (f.eval a) m) (hs : Times p (f.derivative.eval a) n) :
    GoodStart p f a ↔ 2 * n < m := by
  have h1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  rw [GoodStart, hv.size, hs.size, ← pow_mul, mul_comm n 2]
  exact pow_lt_pow_iff_right_of_lt_one₀ (by positivity) (by rw [div_lt_one (by positivity)]; exact h1)

local instance fact5 : Fact (Nat.Prime 5) := ⟨by norm_num⟩
local instance fact7 : Fact (Nat.Prime 7) := ⟨by norm_num⟩
local instance fact19 : Fact (Nat.Prime 19) := ⟨by norm_num⟩

/-- Drill `dev.nt.padic.hensel.what-will-last/good-starts`. The condition `|f(a)|_p < |f'(a)|_p²` holds
for options 1, 2 and 4 and fails for options 0 and 3. Then the values and the slopes of the explanation,
each with the number of times that `p` divides it. The last part is the rule of the note, for every
polynomial with integer coefficients, every prime and every integer: if `p` divides the value `m` times
and the slope `n` times, the condition says `2n < m`. In options 0 and 3 the prime divides the value
more often than the slope, and still the condition fails. -/
theorem good_starts :
    (¬ GoodStart 2 (X ^ 2 - 5) 1 ∧ GoodStart 7 (X ^ 2 - 2) 3 ∧ GoodStart 3 (X ^ 3 - 28) 1 ∧
      ¬ GoodStart 3 (X ^ 3 - 10) 1 ∧ GoodStart 2 (X ^ 2 - 33) 1) ∧
    (((X ^ 2 - 5 : ℤ[X]).eval 1 = -4 ∧ (X ^ 2 - 5 : ℤ[X]).derivative.eval 1 = 2) ∧
      ((X ^ 2 - 2 : ℤ[X]).eval 3 = 7 ∧ (X ^ 2 - 2 : ℤ[X]).derivative.eval 3 = 6) ∧
      ((X ^ 3 - 28 : ℤ[X]).eval 1 = -27 ∧ (X ^ 3 - 28 : ℤ[X]).derivative.eval 1 = 3) ∧
      ((X ^ 3 - 10 : ℤ[X]).eval 1 = -9 ∧ (X ^ 3 - 10 : ℤ[X]).derivative.eval 1 = 3) ∧
      ((X ^ 2 - 33 : ℤ[X]).eval 1 = -32 ∧ (X ^ 2 - 33 : ℤ[X]).derivative.eval 1 = 2)) ∧
    ((Times 2 (-4) 2 ∧ Times 2 2 1) ∧ (Times 7 7 1 ∧ Times 7 6 0) ∧
      (Times 3 (-27) 3 ∧ Times 3 3 1) ∧ (Times 3 (-9) 2 ∧ Times 3 3 1) ∧
      (Times 2 (-32) 5 ∧ Times 2 2 1)) ∧
    (∀ (p : ℕ) [Fact p.Prime] (f : ℤ[X]) (a : ℤ) (m n : ℕ), Times p (f.eval a) m →
      Times p (f.derivative.eval a) n → (GoodStart p f a ↔ 2 * n < m)) := by
  have E : ((X ^ 2 - 5 : ℤ[X]).eval 1 = -4 ∧ (X ^ 2 - 5 : ℤ[X]).derivative.eval 1 = 2) ∧
      ((X ^ 2 - 2 : ℤ[X]).eval 3 = 7 ∧ (X ^ 2 - 2 : ℤ[X]).derivative.eval 3 = 6) ∧
      ((X ^ 3 - 28 : ℤ[X]).eval 1 = -27 ∧ (X ^ 3 - 28 : ℤ[X]).derivative.eval 1 = 3) ∧
      ((X ^ 3 - 10 : ℤ[X]).eval 1 = -9 ∧ (X ^ 3 - 10 : ℤ[X]).derivative.eval 1 = 3) ∧
      ((X ^ 2 - 33 : ℤ[X]).eval 1 = -32 ∧ (X ^ 2 - 33 : ℤ[X]).derivative.eval 1 = 2) := by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> simp
  have T : (Times 2 (-4) 2 ∧ Times 2 2 1) ∧ (Times 7 7 1 ∧ Times 7 6 0) ∧
      (Times 3 (-27) 3 ∧ Times 3 3 1) ∧ (Times 3 (-9) 2 ∧ Times 3 3 1) ∧
      (Times 2 (-32) 5 ∧ Times 2 2 1) := by
    unfold Times
    norm_num
  refine ⟨?_, E, T, fun p _ f a m n hv hs => good_iff hv hs⟩
  obtain ⟨⟨a0, b0⟩, ⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, a4, b4⟩ := E
  obtain ⟨⟨c0, d0⟩, ⟨c1, d1⟩, ⟨c2, d2⟩, ⟨c3, d3⟩, c4, d4⟩ := T
  rw [← a0] at c0; rw [← b0] at d0; rw [← a1] at c1; rw [← b1] at d1
  rw [← a2] at c2; rw [← b2] at d2; rw [← a3] at c3; rw [← b3] at d3
  rw [← a4] at c4; rw [← b4] at d4
  rw [good_iff c0 d0, good_iff c1 d1, good_iff c2 d2, good_iff c3 d3, good_iff c4 d4]
  norm_num

/-! ### Digits -/

/-- Two expansions whose values have the distance `p⁻ᵏ` agree in exactly the last `k` digits before the
first difference. -/
theorem agree_of_dist {p : ℕ} [hp : Fact p.Prime] (k : ℕ) (d e : ℕ → Fin p)
    (h : ‖Expansion.val d - Expansion.val e‖ = (1 / p : ℝ) ^ k) :
    (∀ i < k, d i = e i) ∧ d k ≠ e k := by
  have h1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hq : (1 / p : ℝ) < 1 := by rw [div_lt_one (by positivity)]; exact h1
  have sd := Expansion.splitAtN d 1
  have se := Expansion.splitAtN e 1
  simp only [Expansion.pref, Finset.sum_range_one, pow_zero, mul_one, pow_one] at sd se
  induction k generalizing d e with
  | zero =>
    refine ⟨by simp, fun h0 => ?_⟩
    rw [sd, se, h0, add_sub_add_left_eq_sub, ← mul_sub, norm_mul, Padic.norm_p, pow_zero] at h
    have hle : ‖Expansion.val (Expansion.shift d 1) - Expansion.val (Expansion.shift e 1)‖ ≤ 1 := by
      simpa [sub_eq_add_neg] using (Padic.nonarchimedean _ _).trans
        (max_le (Expansion.integral (Expansion.shift d 1))
          ((norm_neg _).trans_le (Expansion.integral (Expansion.shift e 1))))
    rw [one_div] at hq
    nlinarith [norm_nonneg (Expansion.val (Expansion.shift d 1) -
      Expansion.val (Expansion.shift e 1)), inv_pos.2 (zero_lt_one.trans h1)]
  | succ k ih =>
    have h0 : d 0 = e 0 := by
      have lt : ‖Expansion.val d - Expansion.val e‖ < 1 := by
        rw [h]; exact pow_lt_one₀ (by positivity) hq (by omega)
      have a := Expansion.first d
      have b := Expansion.first e
      have c : ‖(((d 0).val - (e 0).val : ℤ) : ℚ_[p])‖ < 1 := by
        have t := Padic.nonarchimedean (((d 0).val : ℚ_[p]) - Expansion.val d)
          (Expansion.val d - (e 0).val)
        have t' := Padic.nonarchimedean (Expansion.val d - Expansion.val e)
          (Expansion.val e - (e 0).val)
        rw [sub_add_sub_cancel] at t t'
        push_cast
        rw [norm_sub_rev (_ : ℚ_[p]) (Expansion.val d)] at t
        exact t.trans_lt (max_lt a (t'.trans_lt (max_lt lt b)))
      have m := Nat.modEq_iff_dvd.2 ((Padic.norm_intCast_lt_one_iff).1 c)
      exact Fin.ext (m.eq_of_lt_of_lt (e 0).isLt (d 0).isLt).symm
    rw [sd, se, h0, add_sub_add_left_eq_sub, ← mul_sub, norm_mul, Padic.norm_p, pow_succ',
      one_div] at h
    have h' := mul_left_cancel₀ (inv_ne_zero (by positivity)) h
    rw [← one_div] at h'
    obtain ⟨i1, i2⟩ := ih (Expansion.shift d 1) (Expansion.shift e 1) h'
      (by simpa [Expansion.pref] using Expansion.splitAtN (Expansion.shift d 1) 1)
      (by simpa [Expansion.pref] using Expansion.splitAtN (Expansion.shift e 1) 1)
    refine ⟨fun i hi => ?_, i2⟩
    cases i with
    | zero => exact h0
    | succ i => exact i1 i (by omega)

/-- Written in base `p`, the `p`-adic integers `x` and `y` agree in the last `k` digits, and the next
digit is different. -/
def AgreeExactly {p : ℕ} [Fact p.Prime] (x y : ℤ_[p]) (k : ℕ) : Prop :=
  ∃ d e : ℕ → Fin p, Expansion.val d = x ∧ Expansion.val e = y ∧ (∀ i < k, d i = e i) ∧ d k ≠ e k

/-- `r` is a root of `x² = 17`, and it is nearer to `a` than every other root. -/
def NearerRoot (a r : ℤ_[2]) : Prop :=
  r ^ 2 = 17 ∧ ∀ s : ℤ_[2], s ^ 2 = 17 → s ≠ r → ‖a - r‖ < ‖a - s‖

/-- The computation for one start. If `a` is odd and `2` divides `a² - 17` exactly `k + 1` times, where
`k ≥ 2`, then there is a nearer root, and its distance from `a` is `2⁻ᵏ`. -/
theorem nearer (a : ℤ) (k : ℕ) (hk : 2 ≤ k) (hv : Times 2 (a ^ 2 - 17) (k + 1))
    (hs : Times 2 (2 * a) 1) :
    ∃ r : ℤ_[2], NearerRoot a r ∧ ‖(a : ℤ_[2]) - r‖ = (1 / 2 : ℝ) ^ k ∧ AgreeExactly (a : ℤ_[2]) r k := by
  have nv : ‖(a : ℤ_[2]) ^ 2 - 17‖ = (1 / 2 : ℝ) ^ (k + 1) := by
    have := hv.size
    rw [← PadicInt.norm_intCast_eq_padic_norm] at this
    simpa using this
  have ns : ‖2 * (a : ℤ_[2])‖ = 1 / 2 := by
    have := hs.size
    rw [← PadicInt.norm_intCast_eq_padic_norm] at this
    push_cast at this
    simpa using this
  have small : (1 / 2 : ℝ) ^ k ≤ 1 / 4 := by
    calc (1 / 2 : ℝ) ^ k ≤ (1 / 2) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
      _ = 1 / 4 := by norm_num
  let f : ℤ_[2][X] := X ^ 2 - C 17
  have ev (x : ℤ_[2]) : f.eval x = x ^ 2 - 17 := by simp [f]
  have ed : f.derivative.eval (a : ℤ_[2]) = 2 * a := by
    simp [f, one_add_one_eq_two]
  obtain ⟨r, ⟨hr, -⟩, hd, -⟩ := Hensel.newton f a (by
    rw [ev, ed, nv, ns, pow_succ]; linarith)
  rw [ev] at hr
  rw [ev, ed, nv, ns, pow_succ, mul_div_cancel_right₀ _ (by norm_num), norm_sub_rev] at hd
  refine ⟨r, ⟨sub_eq_zero.1 hr, fun s h1 h2 => ?_⟩, hd, ?_⟩
  · have hs : s = -r := by
      have : (s - r) * (s + r) = 0 := by linear_combination h1 - hr
      exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 h2))
    have e : ‖(a : ℤ_[2]) - s‖ = 1 / 2 := by
      rw [← ns, hs]
      apply Hensel.stable
      rw [show (a : ℤ_[2]) - -r - 2 * a = -(a - r) by ring, norm_neg, hd, ns]
      linarith
    rw [hd, e]
    linarith
  · obtain ⟨d, hd'⟩ := Expansion.represent (a : ℤ_[2])
    obtain ⟨e, he⟩ := Expansion.represent r
    refine ⟨d, e, hd', he, agree_of_dist k d e ?_⟩
    rw [hd', he, ← PadicInt.coe_sub, PadicInt.norm_coe, hd]
    norm_num

/-- Drill `dev.nt.padic.hensel.what-will-last/digits-to-trust`. Exactly two `2`-adic integers have the
square `17`. For each of `1`, `7`, `9`, `23` one of them is nearer than the other, and in base `2` the
integer and this root agree in exactly the last `3`, `4`, `5` and `8` digits: the next digit is
different. The distances are `2⁻³`, `2⁻⁴`, `2⁻⁵`, `2⁻⁸`. Every `2`-adic integer has exactly one expansion
in base `2`, so the number of digits that agree does not depend on a choice. The last part has the
values `-16`, `32`, `64`, `512`, which `2` divides `4`, `5`, `6` and `9` times, and the slopes `2a`, which
`2` divides once. -/
theorem digits_to_trust :
    (∃ r s : ℤ_[2], r ≠ s ∧ ∀ x : ℤ_[2], x ^ 2 = 17 ↔ x = r ∨ x = s) ∧
    ((∃ r : ℤ_[2], NearerRoot 1 r ∧ ‖1 - r‖ = (1 / 2 : ℝ) ^ 3 ∧ AgreeExactly 1 r 3) ∧
      (∃ r : ℤ_[2], NearerRoot 7 r ∧ ‖7 - r‖ = (1 / 2 : ℝ) ^ 4 ∧ AgreeExactly 7 r 4) ∧
      (∃ r : ℤ_[2], NearerRoot 9 r ∧ ‖9 - r‖ = (1 / 2 : ℝ) ^ 5 ∧ AgreeExactly 9 r 5) ∧
      (∃ r : ℤ_[2], NearerRoot 23 r ∧ ‖23 - r‖ = (1 / 2 : ℝ) ^ 8 ∧ AgreeExactly 23 r 8)) ∧
    (∀ x : ℤ_[2], ∃! d : ℕ → Fin 2, Expansion.val d = x) ∧
    (((1 : ℤ) ^ 2 - 17 = -16 ∧ (7 : ℤ) ^ 2 - 17 = 32 ∧ (9 : ℤ) ^ 2 - 17 = 64 ∧
        (23 : ℤ) ^ 2 - 17 = 512) ∧
      (Times 2 (-16) 4 ∧ Times 2 32 5 ∧ Times 2 64 6 ∧ Times 2 512 9) ∧
      (Times 2 (2 * 1) 1 ∧ Times 2 (2 * 7) 1 ∧ Times 2 (2 * 9) 1 ∧ Times 2 (2 * 23) 1)) := by
  have n1 := nearer 1 3 (by norm_num) (by unfold Times; norm_num) (by unfold Times; norm_num)
  have n7 := nearer 7 4 (by norm_num) (by unfold Times; norm_num) (by unfold Times; norm_num)
  have n9 := nearer 9 5 (by norm_num) (by unfold Times; norm_num) (by unfold Times; norm_num)
  have n23 := nearer 23 8 (by norm_num) (by unfold Times; norm_num) (by unfold Times; norm_num)
  push_cast at n1 n7 n9 n23
  refine ⟨?_, ⟨n1, n7, n9, n23⟩, fun x => ?_, by norm_num, ?_, ?_⟩
  · obtain ⟨r, ⟨hr, -⟩, -⟩ := n1
    have h0 : r ≠ 0 := by rintro rfl; norm_num at hr
    refine ⟨r, -r, fun h => h0 (self_eq_neg.1 h), fun x => ?_⟩
    rw [← hr, sq_eq_sq_iff_eq_or_eq_neg]
  · obtain ⟨d, hd⟩ := Expansion.represent x
    exact ⟨d, hd, fun e he => Expansion.digitsUnique (he.trans hd.symm)⟩
  · unfold Times; norm_num
  · unfold Times; norm_num

/-! ### Squares -/

/-- An integer that `p` does not divide is a unit of the `p`-adic integers. -/
theorem unit_int {p : ℕ} [Fact p.Prime] {u : ℤ} (hu : ¬ (p : ℤ) ∣ u) : IsUnit (u : ℤ_[p]) := by
  rw [PadicInt.isUnit_iff]
  exact le_antisymm (PadicInt.norm_le_one _)
    (not_lt.1 fun h => hu ((PadicInt.norm_int_lt_one_iff_dvd u).1 h))

/-- A number `2ⁿu` with a unit `u` is a square in the `2`-adic numbers exactly if `n` is even and `u` is `1`
modulo `8`. -/
theorem square_two (n : ℤ) (u : ℤ_[2]) (hu : IsUnit u) :
    IsSquare ((2 : ℚ_[2]) ^ n * u) ↔ Even n ∧ (8 : ℤ_[2]) ∣ u - 1 := by
  have h0 : (u : ℚ_[2]) ≠ 0 := PadicInt.coe_ne_zero.2 hu.ne_zero
  rw [Squares.criterion _ (mul_ne_zero (zpow_ne_zero _ two_ne_zero) h0) (n, u)
    ⟨hu, by push_cast; rfl⟩, Squares.two u hu]

/-- The same for an integer `2ⁿu` with `u` odd. -/
theorem square_two_int (m u : ℤ) (n : ℕ) (hm : m = 2 ^ n * u) (hu : ¬ (2 : ℤ) ∣ u) :
    IsSquare (m : ℚ_[2]) ↔ Even n ∧ (8 : ℤ) ∣ u - 1 := by
  have h := square_two n u (unit_int (p := 2) (by exact_mod_cast hu))
  have h8 : (8 : ℤ_[2]) ∣ (u : ℤ_[2]) - 1 ↔ (8 : ℤ) ∣ u - 1 := by
    have := PadicInt.pow_p_dvd_int_iff (p := 2) 3 (u - 1)
    norm_num at this
    exact this
  rw [h8, Int.even_natCast] at h
  rw [← h, hm]
  push_cast
  rw [zpow_natCast]

/-- For an odd prime, `pⁿu` with a unit `u` is a square exactly if `n` is even and the last digit of `u` is
a square modulo `p`. -/
theorem square_odd {p : ℕ} [hp : Fact p.Prime] (h2 : p ≠ 2) (n : ℤ) (u : ℤ_[p]) (hu : IsUnit u) :
    IsSquare ((p : ℚ_[p]) ^ n * u) ↔ Even n ∧ IsSquare (PadicInt.toZMod u) := by
  have h0 : (u : ℚ_[p]) ≠ 0 := PadicInt.coe_ne_zero.2 hu.ne_zero
  rw [Squares.criterion _ (mul_ne_zero (zpow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)) h0) (n, u)
    ⟨hu, rfl⟩, Squares.odd h2 u hu]

/-- The same for an integer `pⁿu`. -/
theorem square_odd_int {p : ℕ} [hp : Fact p.Prime] (h2 : p ≠ 2) (m u : ℤ) (n : ℕ)
    (hm : m = (p : ℤ) ^ n * u) (hu : ¬ (p : ℤ) ∣ u) :
    IsSquare (m : ℚ_[p]) ↔ Even n ∧ IsSquare (u : ZMod p) := by
  have h := square_odd h2 n u (unit_int hu)
  rw [Int.even_natCast, map_intCast] at h
  rw [← h, hm]
  push_cast
  rw [zpow_natCast]

/-- Drill `dev.nt.padic.hensel.what-will-last/squares-at-two`. In the `2`-adic numbers `-15`, `68` and
`1/9` are squares, and `-1`, `34` and `12` are not. Then the reasons of the explanation, and the rule
behind them: for every unit `u` of the `2`-adic integers and every integer `n` the number `2ⁿu` is a
square exactly if `n` is even and `u` is `1` modulo `8`. -/
theorem squares_at_two :
    (IsSquare (-15 : ℚ_[2]) ∧ ¬ IsSquare (-1 : ℚ_[2]) ∧ IsSquare (68 : ℚ_[2]) ∧
      IsSquare (1 / 9 : ℚ_[2]) ∧ ¬ IsSquare (34 : ℚ_[2]) ∧ ¬ IsSquare (12 : ℚ_[2])) ∧
    (((-15 : ℤ) = 1 - 16 ∧ (-15 : ℤ) ≡ 1 [ZMOD 8]) ∧ (-1 : ℤ) ≡ 7 [ZMOD 8] ∧
      ((68 : ℤ) = 2 ^ 2 * 17 ∧ (17 : ℤ) ≡ 1 [ZMOD 8]) ∧ (1 / 9 : ℚ_[2]) = (1 / 3) ^ 2 ∧
      (34 : ℤ) = 2 ^ 1 * 17 ∧ ((12 : ℤ) = 2 ^ 2 * 3 ∧ ¬ (3 : ℤ) ≡ 1 [ZMOD 8])) ∧
    (∀ (n : ℤ) (u : ℤ_[2]), IsUnit u →
      (IsSquare ((2 : ℚ_[2]) ^ n * u) ↔ Even n ∧ (8 : ℤ_[2]) ∣ u - 1)) := by
  have a := square_two_int (-15) (-15) 0 (by norm_num) (by norm_num)
  have b := square_two_int (-1) (-1) 0 (by norm_num) (by norm_num)
  have c := square_two_int 68 17 2 (by norm_num) (by norm_num)
  have d := square_two_int 34 17 1 (by norm_num) (by norm_num)
  have e := square_two_int 12 3 2 (by norm_num) (by norm_num)
  push_cast at a b c d e
  refine ⟨⟨a.2 (by norm_num), fun h => ?_, c.2 (by norm_num), ⟨1 / 3, by norm_num⟩, fun h => ?_,
    fun h => ?_⟩, ⟨by decide, by decide, by decide, by norm_num, by norm_num, by decide⟩, square_two⟩
  · exact absurd (b.1 h).2 (by norm_num)
  · exact absurd (d.1 h).1 (by decide)
  · exact absurd (e.1 h).2 (by norm_num)

/-- Drill `dev.nt.padic.hensel.what-will-last/where-is-six-a-square`. `6` is a square in the `5`-adic and
in the `19`-adic numbers, and not in the `2`-adic, the `7`-adic and the `3`-adic numbers. Then the reasons
of the explanation: the exponents of `2` and of `3` in `6` are `1`, `6` is `1²` modulo `5` and `25 = 5²`
modulo `19`, and the squares modulo `7` other than `0` are `1`, `2` and `4`. The last two parts are the rules
for `p = 2` and for every odd prime. -/
theorem where_is_six_a_square :
    (¬ IsSquare (6 : ℚ_[2]) ∧ IsSquare (6 : ℚ_[5]) ∧ ¬ IsSquare (6 : ℚ_[7]) ∧
      IsSquare (6 : ℚ_[19]) ∧ ¬ IsSquare (6 : ℚ_[3])) ∧
    ((Times 2 6 1 ∧ Times 3 6 1) ∧ (6 : ℤ) ≡ 1 ^ 2 [ZMOD 5] ∧
      ((6 : ℤ) ≡ 25 [ZMOD 19] ∧ (25 : ℤ) = 5 ^ 2) ∧
      (∀ t : ZMod 7, (t ≠ 0 ∧ IsSquare t) ↔ t = 1 ∨ t = 2 ∨ t = 4)) ∧
    (∀ (n : ℤ) (u : ℤ_[2]), IsUnit u →
      (IsSquare ((2 : ℚ_[2]) ^ n * u) ↔ Even n ∧ (8 : ℤ_[2]) ∣ u - 1)) ∧
    (∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ (n : ℤ) (u : ℤ_[p]), IsUnit u →
      (IsSquare ((p : ℚ_[p]) ^ n * u) ↔ Even n ∧ IsSquare (PadicInt.toZMod u))) := by
  have a := square_two_int 6 3 1 (by norm_num) (by norm_num)
  have b := square_odd_int (p := 5) (by norm_num) 6 6 0 (by norm_num) (by norm_num)
  have c := square_odd_int (p := 7) (by norm_num) 6 6 0 (by norm_num) (by norm_num)
  have d := square_odd_int (p := 19) (by norm_num) 6 6 0 (by norm_num) (by norm_num)
  have e := square_odd_int (p := 3) (by norm_num) 6 2 1 (by norm_num) (by norm_num)
  push_cast at a b c d e
  refine ⟨⟨fun h => ?_, b.2 ⟨by decide, 1, by decide⟩, fun h => ?_, d.2 ⟨by decide, 5, by decide⟩,
    fun h => ?_⟩, ⟨by unfold Times; norm_num, by decide, by decide, by decide⟩, square_two,
    fun p _ h => square_odd h⟩
  · exact absurd (a.1 h).1 (by decide)
  · exact absurd (c.1 h).2 (by decide)
  · exact absurd (e.1 h).1 (by decide)

/-! ### Only the solution zero? -/

/-- Three `2`-adic numbers, the first of them not `0` and at least as large as the others: the sum of
their squares is not `0`. Divide by the first, and look modulo `4`. -/
theorem three_squares_aux {a b c : ℚ_[2]} (ha : a ≠ 0) (hb : ‖b‖ ≤ ‖a‖) (hc : ‖c‖ ≤ ‖a‖) :
    a ^ 2 + b ^ 2 + c ^ 2 ≠ 0 := by
  intro h
  have na : 0 < ‖a‖ := norm_pos_iff.2 ha
  let y : ℤ_[2] := ⟨b / a, (norm_div b a).trans_le ((div_le_one na).2 hb)⟩
  let z : ℤ_[2] := ⟨c / a, (norm_div c a).trans_le ((div_le_one na).2 hc)⟩
  have e : 1 + y ^ 2 + z ^ 2 = 0 := by
    apply PadicInt.ext
    push_cast
    change 1 + (b / a) ^ 2 + (c / a) ^ 2 = 0
    field_simp
    rw [h, mul_zero]
  have m := congrArg (PadicInt.toZModPow (p := 2) 2) e
  simp only [map_add, map_one, map_pow, map_zero] at m
  exact (by decide : ∀ s t : ZMod (2 ^ 2), 1 + s ^ 2 + t ^ 2 ≠ 0) _ _ m

/-- In the `2`-adic numbers a sum of three squares is `0` only if all three numbers are `0`. -/
theorem three_squares (x y z : ℚ_[2]) (h : x ^ 2 + y ^ 2 + z ^ 2 = 0) : x = 0 ∧ y = 0 ∧ z = 0 := by
  by_contra hne
  have pos : ∀ {a b : ℚ_[2]}, ‖b‖ ≤ ‖a‖ → a = 0 → b = 0 := fun hab ha => by
    rw [ha, norm_zero] at hab; exact norm_le_zero_iff.1 hab
  have hx : ‖y‖ ≤ ‖x‖ → ‖z‖ ≤ ‖x‖ → False := fun h1 h2 =>
    three_squares_aux (fun e => hne ⟨e, pos h1 e, pos h2 e⟩) h1 h2 h
  have hy : ‖x‖ ≤ ‖y‖ → ‖z‖ ≤ ‖y‖ → False := fun h1 h2 =>
    three_squares_aux (fun e => hne ⟨pos h1 e, e, pos h2 e⟩) h1 h2
      (by linear_combination h : y ^ 2 + x ^ 2 + z ^ 2 = 0)
  have hz : ‖x‖ ≤ ‖z‖ → ‖y‖ ≤ ‖z‖ → False := fun h1 h2 =>
    three_squares_aux (fun e => hne ⟨pos h1 e, pos h2 e, e⟩) h1 h2
      (by linear_combination h : z ^ 2 + x ^ 2 + y ^ 2 = 0)
  rcases le_total ‖y‖ ‖x‖ with h1 | h1
  · rcases le_total ‖z‖ ‖x‖ with h2 | h2
    · exact hx h1 h2
    · exact hz h2 (h1.trans h2)
  · rcases le_total ‖z‖ ‖y‖ with h2 | h2
    · exact hy h1 h2
    · exact hz (h1.trans h2) h2

/-- An equation `x² = cy²` has only the solution zero exactly if `c` is not a square. -/
theorem only_zero_iff {K : Type*} [Field K] (c : K) :
    (∀ x y : K, x ^ 2 = c * y ^ 2 → x = 0 ∧ y = 0) ↔ ¬ IsSquare c := by
  constructor
  · rintro h ⟨r, hr⟩
    exact one_ne_zero (h r 1 (by rw [hr]; ring)).2
  · intro h x y e
    have hy : y = 0 := by
      by_contra hy
      exact h ⟨x / y, by field_simp; exact e.symm⟩
    subst hy
    exact ⟨by simpa using e, rfl⟩

/-- Drill `dev.nt.padic.hensel.what-will-last/only-zero`. The equations of options 0 and 3 have only the
solution zero in the field that is named; those of options 1, 2 and 4 have others. Then the reasons of
the explanation. Modulo `4` the squares are `0` and `1`, and `4` divides a sum of three squares of integers
only if all three are even. `-2` is `1` modulo `3` and a square in the `3`-adic numbers, so `1, 1` can be
completed to a solution. `-1` is `2²` modulo `5` and a square in the `5`-adic numbers. `3` is not a square
modulo `7`, and not in the `7`-adic numbers; `2` is `3²` modulo `7` and a square there. -/
theorem only_zero :
    ((∀ x y z : ℚ_[2], x ^ 2 + y ^ 2 + z ^ 2 = 0 → x = 0 ∧ y = 0 ∧ z = 0) ∧
      (¬ ∀ x y z : ℚ_[3], x ^ 2 + y ^ 2 + z ^ 2 = 0 → x = 0 ∧ y = 0 ∧ z = 0) ∧
      (¬ ∀ x y : ℚ_[5], x ^ 2 + y ^ 2 = 0 → x = 0 ∧ y = 0) ∧
      (∀ x y : ℚ_[7], x ^ 2 = 3 * y ^ 2 → x = 0 ∧ y = 0) ∧
      (¬ ∀ x y : ℚ_[7], x ^ 2 = 2 * y ^ 2 → x = 0 ∧ y = 0)) ∧
    ((∀ t : ZMod 4, IsSquare t ↔ t = 0 ∨ t = 1) ∧
      (∀ a b c : ℤ, 4 ∣ a ^ 2 + b ^ 2 + c ^ 2 → 2 ∣ a ∧ 2 ∣ b ∧ 2 ∣ c)) ∧
    ((-2 : ℤ) ≡ 1 [ZMOD 3] ∧ IsSquare (-2 : ℚ_[3]) ∧
      ∃ z : ℚ_[3], (1 : ℚ_[3]) ^ 2 + 1 ^ 2 + z ^ 2 = 0) ∧
    ((-1 : ℤ) ≡ 2 ^ 2 [ZMOD 5] ∧ IsSquare (-1 : ℚ_[5])) ∧
    (¬ IsSquare (3 : ZMod 7) ∧ ¬ IsSquare (3 : ℚ_[7])) ∧
    ((2 : ℤ) ≡ 3 ^ 2 [ZMOD 7] ∧ IsSquare (2 : ℚ_[7])) := by
  have a := square_odd_int (p := 3) (by norm_num) (-2) (-2) 0 (by norm_num) (by norm_num)
  have b := square_odd_int (p := 5) (by norm_num) (-1) (-1) 0 (by norm_num) (by norm_num)
  have c := square_odd_int (p := 7) (by norm_num) 3 3 0 (by norm_num) (by norm_num)
  have d := square_odd_int (p := 7) (by norm_num) 2 2 0 (by norm_num) (by norm_num)
  push_cast at a b c d
  have a' := a.2 ⟨by decide, 1, by decide⟩
  have b' := b.2 ⟨by decide, 2, by decide⟩
  have c' : ¬ IsSquare (3 : ℚ_[7]) := fun h => absurd (c.1 h).2 (by decide)
  have d' := d.2 ⟨by decide, 3, by decide⟩
  have z3 : ∃ z : ℚ_[3], (1 : ℚ_[3]) ^ 2 + 1 ^ 2 + z ^ 2 = 0 := by
    obtain ⟨z, hz⟩ := a'
    exact ⟨z, by linear_combination -hz⟩
  refine ⟨⟨three_squares, fun h => ?_, fun h => ?_, (only_zero_iff _).2 c',
    fun h => (only_zero_iff _).1 h d'⟩, ⟨by decide, fun x y z h => ?_⟩, ⟨by decide, a', z3⟩,
    ⟨by decide, b'⟩, ⟨by decide, c'⟩, by decide, d'⟩
  · obtain ⟨z, hz⟩ := z3
    exact one_ne_zero (h 1 1 z hz).1
  · obtain ⟨i, hi⟩ := b'
    exact one_ne_zero (h 1 i (by linear_combination -hi)).1
  · have k : ∀ x y z : ZMod 4, x ^ 2 + y ^ 2 + z ^ 2 = 0 → 2 * x = 0 ∧ 2 * y = 0 ∧ 2 * z = 0 := by
      decide
    have m := k x y z (by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).2 (by exact_mod_cast h))
    have g : ∀ w : ℤ, (2 : ZMod 4) * w = 0 → 2 ∣ w := fun w hw => by
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd (2 * w) 4).1 (by exact_mod_cast hw)
      omega
    exact ⟨g x m.1, g y m.2.1, g z m.2.2⟩

end Arche.Drills.Items.WhatWillLast
