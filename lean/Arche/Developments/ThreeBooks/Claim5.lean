import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace Arche.Developments.ThreeBooks.Claim5

/-!
Certificate for the claim `m5` of `dev.set.numbers.unique.three-books`, the exercise "Nothing moves",
by the three steps of its solution.
-/

section
variable {f : ℝ → ℝ} (one : f 1 = 1) (add : ∀ x y, f (x + y) = f x + f y)
  (mul : ∀ x y, f (x * y) = f x * f y)
include one add mul

/-- First step: the fractions stay where they are. -/
theorem fractions (r : ℚ) : f r = r := by
  have zero : f 0 = 0 := by simpa using add 0 0
  exact map_ratCast (⟨⟨⟨f, one⟩, mul⟩, zero, add⟩ : ℝ →+* ℝ) r

/-- Second step: what is not `0` does not go to `0`, positive numbers have roots, so the order is
kept. -/
theorem order {x y : ℝ} (h : x < y) : f x < f y := by
  have root : √(y - x) * √(y - x) = y - x := Real.mul_self_sqrt (sub_pos.2 h).le
  have hz : √(y - x) ≠ 0 := (Real.sqrt_pos.2 (sub_pos.2 h)).ne'
  have hf : f √(y - x) ≠ 0 := by
    intro h0
    have h1 := mul √(y - x) (√(y - x))⁻¹
    rw [mul_inv_cancel₀ hz, one, h0, zero_mul] at h1
    exact one_ne_zero h1
  have h2 : f y = f x + f √(y - x) * f √(y - x) := by
    rw [← mul, root, ← add, add_sub_cancel]
  have h3 := mul_self_pos.2 hf
  linarith

/-- Third step: no fraction fits between `x` and `f x`. -/
theorem fixed (x : ℝ) : f x = x := by
  rcases lt_trichotomy (f x) x with h | h | h
  · obtain ⟨r, h1, h2⟩ := exists_rat_btwn h
    have h3 := order one add mul h2
    rw [fractions one add mul] at h3
    exact absurd h3 h1.asymm
  · exact h
  · obtain ⟨r, h1, h2⟩ := exists_rat_btwn h
    have h3 := order one add mul h1
    rw [fractions one add mul] at h3
    exact absurd h3 h2.asymm

end

/-- The claim `m5`. It is not assumed that `f` is a bijection. -/
theorem certificate (f : ℝ → ℝ) (one : f 1 = 1) (add : ∀ x y, f (x + y) = f x + f y)
    (mul : ∀ x y, f (x * y) = f x * f y) : ∀ x, f x = x :=
  fixed one add mul

end Arche.Developments.ThreeBooks.Claim5
