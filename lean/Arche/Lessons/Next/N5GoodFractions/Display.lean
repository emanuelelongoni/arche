import Arche.Lessons.First.W8Digits.Finite

/-! Which fraction gives `0.1353383459`? (`x.nt.good-fractions.display.solution`) -/

namespace Arche.Lessons.Next.N5GoodFractions.Display

open Arche.Lessons.First.W8Digits.Finite

/-- The display shows `0.1353383459` for `x`: this is `x`, rounded to ten decimals. -/
def Shows (x : ℝ) : Prop := |x - 0.1353383459| ≤ 1 / 2 * (1 / 10 ^ 10)

/-- Two numbers that give the same ten decimals differ by at most `10⁻¹⁰`. -/
lemma Shows.near {x y : ℝ} (hx : Shows x) (hy : Shows y) : |x - y| ≤ 1 / 10 ^ 10 := by
  have h := abs_sub_le x 0.1353383459 y
  rw [abs_sub_comm (0.1353383459 : ℝ) y] at h
  unfold Shows at hx hy
  linarith

/-- Two different fractions differ by at least one over the product of the denominators. -/
lemma apart {u v x y : ℤ} (hv : 1 ≤ v) (hy : 1 ≤ y) (h : (u / v : ℝ) ≠ x / y) :
    (1 : ℝ) / (y * v) ≤ |(u / v : ℝ) - x / y| := by
  have v0 : (0 : ℝ) < v := by exact_mod_cast (by omega : 0 < v)
  have y0 : (0 : ℝ) < y := by exact_mod_cast (by omega : 0 < y)
  have n0 : u * y - v * x ≠ 0 := fun e => h <| by
    rw [div_eq_div_iff v0.ne' y0.ne']
    exact_mod_cast (by linarith : u * y = x * v)
  have : (1 : ℝ) ≤ |(u * y - v * x : ℝ)| := by exact_mod_cast Int.one_le_abs n0
  rw [div_sub_div _ _ v0.ne' y0.ne', abs_div, abs_of_pos (mul_pos v0 y0), mul_comm (y : ℝ)]
  exact div_le_div_of_nonneg_right this (by positivity)

/-- `x.nt.good-fractions.display.solution`. The digits of the decimal fraction and of `18/133`; the
fraction `18/133` gives the result; no other fraction with a denominator less than `70000` does. The
last statement is the remark. -/
theorem display :
    ((1353383459 / 10 ^ 10 : ℝ) = value 0 [7, 2, 1, 1, 2, 1, 1599743, 3, 7, 2] ∧
      Allowed [7, 2, 1, 1, 2, 1, 1599743, 3, 7, 2] ∧
      value 0 [7, 2, 1, 1, 2, 1] = 18 / 133) ∧
    ((0.13533834586 : ℝ) < 18 / 133 ∧ (18 / 133 : ℝ) < 0.13533834587 ∧ Shows (18 / 133)) ∧
    (∀ u v : ℤ, 1 ≤ v → v < 70000 → Shows (u / v) → (u / v : ℝ) = 18 / 133) ∧
    (∀ u v x y : ℤ, 1 ≤ v → v ≤ 70000 → 1 ≤ y → y ≤ 70000 → Shows (u / v) → Shows (x / y) →
      (u / v : ℝ) = x / y) := by
  have S : Shows (18 / 133) := by unfold Shows; rw [abs_le]; constructor <;> norm_num
  refine ⟨⟨by norm_num [value, cf], by simp [Allowed], by norm_num [value, cf]⟩,
    ⟨by norm_num, by norm_num, S⟩, fun u v hv h7 h => ?_, fun u v x y hv h7 hy g7 h g => ?_⟩
  · by_contra ne
    have A := apart (x := 18) (y := 133) hv (by norm_num) (by push_cast; exact ne)
    push_cast at A
    have N := h.near S
    have v0 : (0 : ℝ) < v := by exact_mod_cast (by omega : 0 < v)
    have v7 : (v : ℝ) < 70000 := by exact_mod_cast h7
    have B : (1 : ℝ) / (133 * 70000) < 1 / (133 * v) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    have C : (1 : ℝ) / 10 ^ 7 < 1 / (133 * 70000) := by norm_num
    norm_num at *; linarith
  · by_contra ne
    have A := apart hv hy ne
    have N := h.near g
    have v0 : (0 : ℝ) < v := by exact_mod_cast (by omega : 0 < v)
    have y0 : (0 : ℝ) < y := by exact_mod_cast (by omega : 0 < y)
    have v7 : (v : ℝ) ≤ 70000 := by exact_mod_cast h7
    have y7 : (y : ℝ) ≤ 70000 := by exact_mod_cast g7
    have B : (1 : ℝ) / (70000 * 70000) ≤ 1 / (y * v) :=
      one_div_le_one_div_of_le (by positivity) (by gcongr)
    norm_num at *; linarith

end Arche.Lessons.Next.N5GoodFractions.Display
