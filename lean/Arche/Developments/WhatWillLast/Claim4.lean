import Mathlib.NumberTheory.Padics.PadicNorm
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.WhatWillLast.Claim4

open Polynomial

/-!
Certificate for the claim `m4` of `dev.nt.padic.hensel.what-will-last`, stated in the section
"Newton does not run away".

The exponent of 2 in a rational number `q ≠ 0` is `padicValRat 2 q`, and its size `|q|_2` is
`padicNorm 2 q`. Mathlib gives the number 0 the exponent 0, so an exponent `≥ 3` says that the number
is not 0.
-/

/-- The polynomial `x ^ 2 - 17`. -/
noncomputable def f : ℚ[X] := X ^ 2 - C 17

/-- Newton's step `a - f(a) / f'(a)`. -/
noncomputable def step (a : ℚ) : ℚ := a - f.eval a / f.derivative.eval a

theorem eval_f (a : ℚ) : f.eval a = a ^ 2 - 17 := by simp [f]

theorem eval_f' (a : ℚ) : f.derivative.eval a = 2 * a := by
  simp [f]; left; norm_num

theorem step_eq (a : ℚ) : step a = a - (a ^ 2 - 17) / (2 * a) := by
  rw [step, eval_f, eval_f']

/-- A number of size 1 is not 0 and has the exponent 0. -/
theorem val_of_norm {a : ℚ} (h : padicNorm 2 a = 1) : a ≠ 0 ∧ padicValRat 2 a = 0 := by
  have h0 : a ≠ 0 := by rintro rfl; simp at h
  refine ⟨h0, ?_⟩
  rw [padicNorm.eq_zpow_of_ne_zero h0] at h
  have := (zpow_eq_one_iff_right₀ (by norm_num : (0 : ℚ) ≤ ((2 : ℕ) : ℚ)) (by norm_num)).mp h
  omega

/-- For `a` of size 1 the exponent of 2 in the slope `2 a` is 1. -/
theorem val_slope {a : ℚ} (h : padicNorm 2 a = 1) : padicValRat 2 (2 * a) = 1 := by
  obtain ⟨h0, hv⟩ := val_of_norm h
  have h2 : padicValRat 2 (2 : ℚ) = 1 := by
    simpa using padicValRat.self (p := 2) (by norm_num)
  rw [padicValRat.mul two_ne_zero h0, hv, h2, add_zero]

/-- The rule: `m` times becomes `2 m - 2` times. -/
theorem rule {a : ℚ} {m : ℕ} (h : padicNorm 2 a = 1) (hm : 3 ≤ m)
    (hv : padicValRat 2 (f.eval a) = m) :
    padicNorm 2 (step a) = 1 ∧ padicValRat 2 (f.eval (step a)) = 2 * m - 2 := by
  obtain ⟨h0, -⟩ := val_of_norm h
  have hf : f.eval a ≠ 0 := by
    intro e; rw [e, padicValRat.zero] at hv; omega
  have h2a : 2 * a ≠ 0 := mul_ne_zero two_ne_zero h0
  set q := f.eval a / (2 * a) with hq
  have q0 : q ≠ 0 := div_ne_zero hf h2a
  have qv : padicValRat 2 q = m - 1 := by rw [hq, padicValRat.div hf h2a, hv, val_slope h]
  have es : step a = a + -q := by rw [step, eval_f', ← sub_eq_add_neg]
  have ev : f.eval (step a) = q ^ 2 := by
    have : q * (2 * a) = a ^ 2 - 17 := by rw [hq, div_mul_cancel₀ _ h2a, eval_f]
    rw [eval_f, es]
    linear_combination -this
  have qn : padicNorm 2 (-q) < 1 := by
    rw [padicNorm.neg, padicNorm.eq_zpow_of_ne_zero q0, qv]
    exact zpow_lt_one_of_neg₀ (by norm_num) (by omega)
  refine ⟨?_, ?_⟩
  · rw [es, padicNorm.add_eq_max_of_ne (by rw [h]; exact qn.ne'), h, max_eq_left qn.le]
  · rw [ev, padicValRat.pow, qv]
    push_cast
    ring

/-- The claim `m4`. -/
theorem certificate :
    -- the values, the slopes and the step are those of the page
    (∀ a : ℚ, f.eval a = a ^ 2 - 17 ∧ f.derivative.eval a = 2 * a) ∧
    -- the four numbers of the table
    (step 1 = 9 ∧ step 9 = 49 / 9 ∧ step (49 / 9) = 1889 / 441) ∧
    -- the exponents of 2 in the values, the one after the table included
    (padicValRat 2 (f.eval 1) = 4 ∧ padicValRat 2 (f.eval 9) = 6 ∧
      padicValRat 2 (f.eval (49 / 9)) = 10 ∧ padicValRat 2 (f.eval (1889 / 441)) = 18 ∧
      padicValRat 2 (f.eval (step (1889 / 441))) = 34) ∧
    -- the exponents of 2 in the slopes
    (padicValRat 2 (f.derivative.eval 1) = 1 ∧ padicValRat 2 (f.derivative.eval 9) = 1 ∧
      padicValRat 2 (f.derivative.eval (49 / 9)) = 1 ∧
      padicValRat 2 (f.derivative.eval (1889 / 441)) = 1 ∧
      padicValRat 2 (f.derivative.eval (step (1889 / 441))) = 1) ∧
    -- the general rule
    ∀ (a : ℚ) (m : ℕ), padicNorm 2 a = 1 → 3 ≤ m → padicValRat 2 (f.eval a) = m →
      padicNorm 2 (step a) = 1 ∧ padicValRat 2 (f.eval (step a)) = 2 * m - 2 := by
  have s1 : step 1 = 9 := by rw [step_eq]; norm_num
  have s2 : step 9 = 49 / 9 := by rw [step_eq]; norm_num
  have s3 : step (49 / 9) = 1889 / 441 := by rw [step_eq]; norm_num
  have n1 : padicNorm 2 1 = 1 := padicNorm.one
  have v1 : padicValRat 2 (f.eval 1) = (4 : ℕ) := by
    rw [eval_f, show (1 : ℚ) ^ 2 - 17 = -(((2 : ℕ) : ℚ) ^ 4) by norm_num, padicValRat.neg,
      padicValRat.pow, padicValRat.self (by norm_num)]
    norm_num
  obtain ⟨n2, v2⟩ := rule n1 (by norm_num) v1
  rw [s1] at n2 v2
  obtain ⟨n3, v3⟩ := rule n2 (m := 6) (by norm_num) (by rw [v2]; norm_num)
  rw [s2] at n3 v3
  obtain ⟨n4, v4⟩ := rule n3 (m := 10) (by norm_num) (by rw [v3]; norm_num)
  rw [s3] at n4 v4
  obtain ⟨n5, v5⟩ := rule n4 (m := 18) (by norm_num) (by rw [v4]; norm_num)
  refine ⟨fun a => ⟨eval_f a, eval_f' a⟩, ⟨s1, s2, s3⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_,
    fun a m h hm hv => rule h hm hv⟩
  · rw [v1]; norm_num
  · rw [v2]; norm_num
  · rw [v3]; norm_num
  · rw [v4]; norm_num
  · rw [v5]; norm_num
  · simp only [eval_f']
    exact ⟨val_slope n1, val_slope n2, val_slope n3, val_slope n4, val_slope n5⟩

end Arche.Developments.WhatWillLast.Claim4
