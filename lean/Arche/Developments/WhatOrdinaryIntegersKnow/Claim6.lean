import Arche.Developments.WhatOrdinaryIntegersKnow.Claim3

set_option autoImplicit false

namespace Arche.Developments.WhatOrdinaryIntegersKnow.Claim6

/-!
Certificate for the claim `m6` of `dev.nt.whole.norm.what-ordinary-integers-know`, stated in the
problem "Why Newton skips".

`x_k` and `y_k` are the integers with `(1 + √2)^k = x_k + y_k√2`. In the statements below they are
any integers with this property; the first statement says that there is exactly one such pair.
-/

/-- The claim `m6`. -/
theorem certificate :
    (∀ k : ℕ, 1 ≤ k → ∃! c : ℤ × ℤ, (1 + √2) ^ k = c.1 + c.2 * √2) ∧
    -- (a) one step of Newton's method, and the square
    (∀ x y : ℤ, 0 < x → 0 < y →
      ((x : ℝ) / y + 2 / ((x : ℝ) / y)) / 2 = ((x ^ 2 + 2 * y ^ 2 : ℤ) : ℝ) / (2 * x * y : ℤ) ∧
      ((x : ℝ) + y * √2) ^ 2 = (x ^ 2 + 2 * y ^ 2 : ℤ) + (2 * x * y : ℤ) * √2) ∧
    -- (b) the step sends `x_k/y_k` to `x_(2k)/y_(2k)`
    (∀ k : ℕ, 1 ≤ k → ∀ x y x' y' : ℤ, (1 + √2) ^ k = x + y * √2 →
      (1 + √2) ^ (2 * k) = x' + y' * √2 →
      ((x : ℝ) / y + 2 / ((x : ℝ) / y)) / 2 = (x' : ℝ) / y') ∧
    -- the fractions for 2, 4 and 8
    (∀ x y : ℤ, (1 + √2) ^ 2 = x + y * √2 → x = 3 ∧ y = 2) ∧
    (∀ x y : ℤ, (1 + √2) ^ 4 = x + y * √2 → x = 17 ∧ y = 12) ∧
    (∀ x y : ℤ, (1 + √2) ^ 8 = x + y * √2 → x = 577 ∧ y = 408) ∧
    -- (c) the distance from `√2`
    (∀ k : ℕ, 1 ≤ k → ∀ x y : ℤ, (1 + √2) ^ k = x + y * √2 →
      |(x : ℝ) / y - √2| < 1 / (2 * (y : ℝ) ^ 2)) := by
  have h2 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have step (x y : ℤ) (hx : 0 < x) (hy : 0 < y) :
      ((x : ℝ) / y + 2 / ((x : ℝ) / y)) / 2 = ((x ^ 2 + 2 * y ^ 2 : ℤ) : ℝ) / (2 * x * y : ℤ) := by
    have hx' : (0 : ℝ) < x := by exact_mod_cast hx
    have hy' : (0 : ℝ) < y := by exact_mod_cast hy
    push_cast
    field_simp
  have square (x y : ℤ) :
      ((x : ℝ) + y * √2) ^ 2 = (x ^ 2 + 2 * y ^ 2 : ℤ) + (2 * x * y : ℤ) * √2 := by
    push_cast
    linear_combination (y : ℝ) ^ 2 * h2
  obtain ⟨unique, facts, -, two, -, four⟩ := Claim3.certificate
  refine ⟨unique, fun x y hx hy => ⟨step x y hx hy, square x y⟩, ?_, two, four, ?_, ?_⟩
  · intro k hk x y x' y' h h'
    obtain ⟨hx, hy, -⟩ := facts k hk x y h
    rw [mul_comm, pow_mul, h, square] at h'
    obtain ⟨rfl, rfl⟩ := Claim3.coordinates h'
    exact step x y hx hy
  · intro x y h
    refine Claim3.coordinates (h.symm.trans ?_)
    have e4 : (1 + √2) ^ 4 = ((17 : ℤ) : ℝ) + (12 : ℤ) * √2 := by
      push_cast
      linear_combination (√2 ^ 2 + 4 * √2 + 8) * h2
    rw [show (8 : ℕ) = 4 * 2 from rfl, pow_mul, e4, square]
    norm_num
  · intro k hk x y h
    obtain ⟨x', y', h', hxy, hy, hn⟩ := Claim3.powers k hk
    obtain ⟨rfl, rfl⟩ := Claim3.coordinates (h.symm.trans h')
    have hy' : (0 : ℝ) < y := by exact_mod_cast hy
    have hxy' : (y : ℝ) ≤ x := by exact_mod_cast hxy
    have hn' : (x : ℝ) ^ 2 - 2 * y ^ 2 = (-1) ^ k := by exact_mod_cast hn
    have one : 1 ≤ (x : ℝ) / y := (one_le_div hy').mpr hxy'
    have root : 1 < √2 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    have large : 2 < (x : ℝ) / y + √2 := by linarith
    -- the norm of `x_k + y_k√2`, divided by `y_k²`
    have product : |(x : ℝ) / y - √2| * ((x : ℝ) / y + √2) = 1 / (y : ℝ) ^ 2 := by
      have e : ((x : ℝ) / y - √2) * ((x : ℝ) / y + √2) = (-1) ^ k / (y : ℝ) ^ 2 := by
        rw [← hn']
        field_simp
        linear_combination (-(y : ℝ) ^ 2) * h2
      rw [← abs_of_pos (show 0 < (x : ℝ) / y + √2 by linarith), ← abs_mul, e, abs_div, abs_pow,
        abs_neg, abs_one, one_pow, abs_of_pos (by positivity)]
    have pos : 0 < |(x : ℝ) / y - √2| := by
      refine lt_of_le_of_ne (abs_nonneg _) fun zero => ?_
      rw [← zero, zero_mul] at product
      have : 0 < 1 / (y : ℝ) ^ 2 := by positivity
      linarith
    have half : 1 / (2 * (y : ℝ) ^ 2) = 1 / (y : ℝ) ^ 2 / 2 := by
      field_simp
    rw [half, ← product]
    nlinarith

end Arche.Developments.WhatOrdinaryIntegersKnow.Claim6
