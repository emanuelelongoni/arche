import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.WhatOrdinaryIntegersKnow.Claim2

/-!
Certificate for the claim `m2` of `dev.nt.whole.norm.what-ordinary-integers-know`, stated in the
section "To multiply is to move a grid".
-/

/-- The set of all `x + y√2` with integers `x` and `y`. -/
def grid : Set ℝ := {z | ∃ x y : ℤ, z = x + y * √2}

/-- The claim `m2`. -/
theorem certificate :
    -- if `a² - 2b²` is 1 or -1, multiplication by `a + b√2` is a bijection of the grid to itself
    (∀ a b : ℤ, a ^ 2 - 2 * b ^ 2 = 1 ∨ a ^ 2 - 2 * b ^ 2 = -1 →
      Set.BijOn (fun z : ℝ => (a + b * √2) * z) grid grid) ∧
    -- this holds for `1 + √2`
    ((1 : ℤ) ^ 2 - 2 * 1 ^ 2 = -1 ∧ Set.BijOn (fun z : ℝ => (1 + √2) * z) grid grid) ∧
    -- the image under `2 + √2` consists exactly of the `x + y√2` with an even `x`
    (fun z : ℝ => (2 + √2) * z) '' grid = {z | ∃ x y : ℤ, Even x ∧ z = x + y * √2} ∧
    -- a square integer matrix with the determinant 1 or -1 has an inverse with integer entries
    (∀ {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℤ), M.det = 1 ∨ M.det = -1 →
      ∃ N : Matrix n n ℤ, M * N = 1 ∧ N * M = 1) := by
  have h2 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have main : ∀ a b : ℤ, a ^ 2 - 2 * b ^ 2 = 1 ∨ a ^ 2 - 2 * b ^ 2 = -1 →
      Set.BijOn (fun z : ℝ => (a + b * √2) * z) grid grid := by
    intro a b hab
    -- `e` is the determinant, and `e (a - b√2)` is the inverse
    obtain ⟨e, he, e1⟩ : ∃ e : ℤ, a ^ 2 - 2 * b ^ 2 = e ∧ e * e = 1 := by
      rcases hab with h | h
      · exact ⟨1, h, by norm_num⟩
      · exact ⟨-1, h, by norm_num⟩
    have he' : (a : ℝ) ^ 2 - 2 * b ^ 2 = e := by exact_mod_cast he
    have e1' : (e : ℝ) * e = 1 := by exact_mod_cast e1
    have inv : ((a : ℝ) + b * √2) * (e * (a - b * √2)) = 1 := by
      linear_combination e1' + (e : ℝ) * he' - (e : ℝ) * b ^ 2 * h2
    refine ⟨?_, fun z _ w _ hzw => mul_left_cancel₀ (left_ne_zero_of_mul (inv ▸ one_ne_zero)) hzw,
      ?_⟩
    · rintro z ⟨x, y, rfl⟩
      refine ⟨a * x + 2 * b * y, a * y + b * x, ?_⟩
      push_cast
      linear_combination (b : ℝ) * y * h2
    · rintro z ⟨x, y, rfl⟩
      refine ⟨e * (a - b * √2) * (x + y * √2),
        ⟨e * (a * x - 2 * b * y), e * (a * y - b * x), ?_⟩, ?_⟩
      · push_cast
        linear_combination (-(e : ℝ) * b * y) * h2
      · change ((a : ℝ) + b * √2) * (e * (a - b * √2) * (x + y * √2)) = x + y * √2
        rw [← mul_assoc, inv, one_mul]
  refine ⟨main, ⟨by norm_num, by simpa using main 1 1 (by norm_num)⟩, ?_, fun M hM => ?_⟩
  · ext z
    constructor
    · rintro ⟨_, ⟨x, y, rfl⟩, rfl⟩
      refine ⟨2 * (x + y), x + 2 * y, even_two_mul _, ?_⟩
      push_cast
      linear_combination (y : ℝ) * h2
    · rintro ⟨x, y, ⟨k, rfl⟩, rfl⟩
      refine ⟨_, ⟨2 * k - y, y - k, rfl⟩, ?_⟩
      push_cast
      linear_combination ((y : ℝ) - k) * h2
  · have unit : IsUnit M.det := Int.isUnit_iff.mpr hM
    exact ⟨M⁻¹, Matrix.mul_nonsing_inv M unit, Matrix.nonsing_inv_mul M unit⟩

end Arche.Developments.WhatOrdinaryIntegersKnow.Claim2
