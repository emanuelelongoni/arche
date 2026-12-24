import Arche.Lessons.RealClosed.Closed

/-! # A positive root of a quadratic polynomial (x.logic.real.positive-root.solution) -/

open Polynomial
namespace Arche.Lessons.RealClosed.PositiveRoot

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

section
variable [IsRealClosed R]

/-- Step 1. If `q < 0`, the polynomial is negative at `0` and positive at `1 + |p| + |q|`. -/
lemma exists_root_of_neg {p q : R} (hq : q < 0) : ∃ x, 0 < x ∧ x ^ 2 + p * x + q = 0 := by
  have h1 : 0 < (1 + |p| + |q|) ^ 2 + p * (1 + |p| + |q|) + q := by
    nlinarith [neg_abs_le p, neg_abs_le q, abs_nonneg p, abs_nonneg q,
      mul_nonneg (by linarith [neg_abs_le p] : 0 ≤ |p| + p)
        (by positivity : 0 ≤ 1 + |p| + |q|)]
  obtain ⟨c, h0, -, hc⟩ := Closed.rootsBetween (X ^ 2 + C p * X + C q) 0 (1 + |p| + |q|)
    (by positivity) (.inl ⟨by simpa using hq, by simpa using h1⟩)
  exact ⟨c, h0, by simpa using hc⟩

/-- Step 2. If `q ≥ 0`, there is a positive root if and only if `p < 0` and `p² - 4q ≥ 0`. -/
lemma exists_root_iff_of_nonneg {p q : R} (hq : 0 ≤ q) :
    (∃ x, 0 < x ∧ x ^ 2 + p * x + q = 0) ↔ p < 0 ∧ 0 ≤ p ^ 2 - 4 * q := by
  constructor
  · rintro ⟨x, hx, h⟩
    have h1 : (2 * x + p) ^ 2 = p ^ 2 - 4 * q := by linear_combination 4 * h
    have h2 : p * x = -x ^ 2 - q := by linear_combination h
    have h3 : p * x < 0 := by rw [h2]; linarith [pow_pos hx 2]
    exact ⟨neg_of_mul_neg_left h3 hx.le, h1 ▸ sq_nonneg _⟩
  · rintro ⟨hp, hd⟩
    obtain ⟨t, ht⟩ := (Closed.nonneg_iff _).1 hd
    have hs : |t| ^ 2 = p ^ 2 - 4 * q := by rw [sq_abs, ht]
    exact ⟨(|t| - p) / 2, by linarith [abs_nonneg t], by linear_combination hs / 4⟩

end

/-- x.logic.real.positive-root.solution. In every real closed field the formula
`∃ x (x > 0 ∧ x² + px + q = 0)` is equivalent to `q < 0 ∨ (p < 0 ∧ p² - 4q ≥ 0)`. -/
theorem positiveRoot (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [IsRealClosed R] (p q : R) :
    (∃ x, 0 < x ∧ x ^ 2 + p * x + q = 0) ↔ q < 0 ∨ (p < 0 ∧ 0 ≤ p ^ 2 - 4 * q) := by
  rcases lt_or_ge q 0 with hq | hq
  · exact ⟨fun _ => .inl hq, fun _ => exists_root_of_neg hq⟩
  · rw [exists_root_iff_of_nonneg hq]
    exact ⟨.inr, fun h => h.resolve_left (not_lt.2 hq)⟩

end Arche.Lessons.RealClosed.PositiveRoot
