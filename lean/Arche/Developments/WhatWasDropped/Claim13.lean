import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.WhatWasDropped.Claim13

/-!
Certificate for the claim `m13` of `dev.ana.deriv.newton.what-was-dropped`, stated in the problem
"Numbers that end in themselves".
-/

open Polynomial

/-- The step `3e² - 2e³`. -/
def step {R : Type*} [CommRing R] (e : R) : R := 3 * e ^ 2 - 2 * e ^ 3

/-- The product of the two formulas of the hint. -/
theorem product {R : Type*} [CommRing R] (e : R) :
    step e * (1 - step e) = (e * (1 - e)) ^ 2 * ((3 - 2 * e) * (1 + 2 * e)) := by
  unfold step; ring

/-- If `m` divides `e² - e`, then `m²` divides `e'² - e'`. -/
theorem squared {R : Type*} [CommRing R] {m e : R} (h : m ∣ e ^ 2 - e) :
    m ^ 2 ∣ step e ^ 2 - step e := by
  obtain ⟨k, hk⟩ := h
  exact ⟨-(k ^ 2 * ((3 - 2 * e) * (1 + 2 * e))), by
    linear_combination (-1 : R) * product e -
      ((3 - 2 * e) * (1 + 2 * e)) * (e ^ 2 - e + m * k) * hk⟩

/-- The claim `m13`. -/
theorem certificate :
    (∀ {R : Type*} [CommRing R] (e : R),
      -- the formulas of the hint, and their product
      step e = e ^ 2 * (3 - 2 * e) ∧ 1 - step e = (1 - e) ^ 2 * (1 + 2 * e) ∧
      step e * (1 - step e) = (e * (1 - e)) ^ 2 * ((3 - 2 * e) * (1 + 2 * e)) ∧
      -- the connection with Newton's method for `e² - e`
      (X ^ 2 - X : R[X]).derivative.eval e = 2 * e - 1 ∧
      (2 * e - 1) ^ 2 = 1 + 4 * (e ^ 2 - e) ∧
      e - (e ^ 2 - e) * (2 * e - 1) = step e) ∧
    -- the number of digits is doubled
    (∀ m e : ℤ, m ∣ e ^ 2 - e → m ^ 2 ∣ step e ^ 2 - step e) ∧
    -- the walk from 5
    ((10 : ℤ) ∣ 5 ^ 2 - 5 ∧ step (5 : ℤ) = -175 ∧ -175 ≡ 25 [ZMOD 100] ∧
      step (25 : ℤ) = -29375 ∧ -29375 ≡ 625 [ZMOD 10 ^ 4] ∧
      step (625 : ℤ) ≡ 12890625 [ZMOD 10 ^ 8]) ∧
    -- the squares end in the numbers themselves
    (5 ^ 2 % 10 = 5 ∧ 25 ^ 2 % 100 = 25 ∧ 625 ^ 2 % 1000 = 625 ∧
      625 ^ 2 ≡ 625 [ZMOD 10 ^ 4] ∧
      10 ^ 7 ≤ 12890625 ∧ 12890625 < 10 ^ 8 ∧ 12890625 ^ 2 ≡ 12890625 [ZMOD 10 ^ 8]) := by
  refine ⟨fun e => ⟨by unfold step; ring, by unfold step; ring, product e, by simp; norm_num, by ring,
    by unfold step; ring⟩, fun m e => squared, ?_, ?_⟩
  · unfold step Int.ModEq; norm_num
  · unfold Int.ModEq; norm_num

end Arche.Developments.WhatWasDropped.Claim13
