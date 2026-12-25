import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.WhatOrdinaryIntegersKnow.Claim3

/-!
Certificate for the claim `m3` of `dev.nt.whole.norm.what-ordinary-integers-know`, stated in the
pause on the powers of `1 + √2`.
-/

/-- An integer combination of 1 and `√2` has only one pair of coordinates. -/
theorem coordinates {x y x' y' : ℤ} (h : (x : ℝ) + y * √2 = x' + y' * √2) : x = x' ∧ y = y' := by
  have hy : y = y' := by
    by_contra ne
    have ne' : ((y : ℝ) - y') ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast ne)
    refine irrational_sqrt_two ⟨((x' - x : ℤ) : ℚ) / ((y - y' : ℤ) : ℚ), ?_⟩
    push_cast
    rw [div_eq_iff ne']
    linear_combination -h
  subst hy
  exact ⟨by exact_mod_cast add_right_cancel h, rfl⟩

/-- For `k ≥ 1` there are coordinates with `x ≥ y ≥ 1` and `x² - 2y² = (-1)^k`. -/
theorem powers (k : ℕ) (hk : 1 ≤ k) : ∃ x y : ℤ, (1 + √2) ^ k = x + y * √2 ∧
    y ≤ x ∧ 0 < y ∧ x ^ 2 - 2 * y ^ 2 = (-1) ^ k := by
  have h2 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  induction k, hk using Nat.le_induction with
  | base => exact ⟨1, 1, by simp, le_rfl, one_pos, by norm_num⟩
  | succ k _ ih =>
    obtain ⟨x, y, h, hxy, hy, hn⟩ := ih
    refine ⟨x + 2 * y, x + y, ?_, by omega, by omega, ?_⟩
    · rw [pow_succ, h]
      push_cast
      linear_combination (y : ℝ) * h2
    · rw [pow_succ (-1 : ℤ) k, ← hn]
      ring

/-- The claim `m3`. -/
theorem certificate :
    -- for every `k ≥ 1` there is exactly one pair of integers `(x_k, y_k)`
    (∀ k : ℕ, 1 ≤ k → ∃! c : ℤ × ℤ, (1 + √2) ^ k = c.1 + c.2 * √2) ∧
    -- both are positive, `x_k² - 2y_k² = (-1)^k` and `|(x_k/y_k)² - 2| = 1/y_k²`
    (∀ k : ℕ, 1 ≤ k → ∀ x y : ℤ, (1 + √2) ^ k = x + y * √2 →
      0 < x ∧ 0 < y ∧ x ^ 2 - 2 * y ^ 2 = (-1) ^ k ∧
        |((x : ℚ) / y) ^ 2 - 2| = 1 / (y : ℚ) ^ 2) ∧
    -- the first four pairs: 1/1, 3/2, 7/5, 17/12
    (∀ x y : ℤ, (1 + √2) ^ 1 = x + y * √2 → x = 1 ∧ y = 1) ∧
    (∀ x y : ℤ, (1 + √2) ^ 2 = x + y * √2 → x = 3 ∧ y = 2) ∧
    (∀ x y : ℤ, (1 + √2) ^ 3 = x + y * √2 → x = 7 ∧ y = 5) ∧
    (∀ x y : ℤ, (1 + √2) ^ 4 = x + y * √2 → x = 17 ∧ y = 12) := by
  have h2 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  refine ⟨fun k hk => ?_, fun k hk x y h => ?_, fun x y h => ?_, fun x y h => ?_,
    fun x y h => ?_, fun x y h => ?_⟩
  · obtain ⟨x, y, h, -⟩ := powers k hk
    refine ⟨(x, y), h, fun c hc => ?_⟩
    obtain ⟨h1, h2⟩ := coordinates (hc.symm.trans h)
    exact Prod.ext h1 h2
  · obtain ⟨x', y', h', hxy, hy, hn⟩ := powers k hk
    obtain ⟨rfl, rfl⟩ := coordinates (h.symm.trans h')
    refine ⟨by omega, hy, hn, ?_⟩
    have hy' : (0 : ℚ) < y := by exact_mod_cast hy
    have hn' : (x : ℚ) ^ 2 - 2 * y ^ 2 = (-1) ^ k := by exact_mod_cast hn
    have e : ((x : ℚ) / y) ^ 2 - 2 = (-1) ^ k / (y : ℚ) ^ 2 := by
      rw [← hn']
      field_simp
    rw [e, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by positivity)]
  · exact coordinates (h.symm.trans (by push_cast; ring))
  · exact coordinates (h.symm.trans (by push_cast; linear_combination h2))
  · exact coordinates (h.symm.trans (by push_cast; linear_combination (√2 + 3) * h2))
  · exact coordinates (h.symm.trans (by
      push_cast; linear_combination (√2 ^ 2 + 4 * √2 + 8) * h2))

end Arche.Developments.WhatOrdinaryIntegersKnow.Claim3
