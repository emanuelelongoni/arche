import Arche.Developments.MissingBorder.Basic

set_option autoImplicit false

namespace Arche.Developments.MissingBorder.Claim4

/-!
Certificate for the claim `m4` of `dev.ana.line.supremum.the-missing-border`, stated in the section
"Two crowds and nobody between them", on the step.
-/

/-- The claim `m4`, in any ordered field, so for fractions and for real numbers. -/
theorem certificate {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    -- growing a sheet of `p` by `q`; the identity holds for `p < q` too
    (∀ p q : K, 0 < p → 0 < q → (p + 2 * q) / (p + q) = (p / q + 2) / (p / q + 1)) ∧
    ∀ r : K, 0 < r →
      -- and then halving it
      2 / ((r + 2) / (r + 1)) = (2 * r + 2) / (r + 2) ∧
      -- the two differences
      (2 * r + 2) / (r + 2) - r = (2 - r ^ 2) / (r + 2) ∧
      ((2 * r + 2) / (r + 2)) ^ 2 - 2 = 2 * (r ^ 2 - 2) / (r + 2) ^ 2 ∧
      -- the step stays on its side
      (r ^ 2 < 2 → r < (2 * r + 2) / (r + 2) ∧ ((2 * r + 2) / (r + 2)) ^ 2 < 2) ∧
      (2 < r ^ 2 → 0 < (2 * r + 2) / (r + 2) ∧ (2 * r + 2) / (r + 2) < r ∧
        2 < ((2 * r + 2) / (r + 2)) ^ 2) ∧
      -- the distance of the square from 2 is at most half of what it was, and less if it was not 0
      |((2 * r + 2) / (r + 2)) ^ 2 - 2| ≤ |r ^ 2 - 2| / 2 ∧
      (r ^ 2 ≠ 2 → |((2 * r + 2) / (r + 2)) ^ 2 - 2| < |r ^ 2 - 2| / 2) := by
  refine ⟨fun p q hp hq => by field_simp, fun r hr => ?_⟩
  have two : (1 : K) < 2 := one_lt_two
  have sq := step_sq_sub two hr
  have d := step_sub two hr
  have pos := step_pos two hr
  have up := step_up two hr
  have down := step_down two hr
  rw [step_two] at sq d pos up down
  have sq' : ((2 * r + 2) / (r + 2)) ^ 2 - 2 = 2 * (r ^ 2 - 2) / (r + 2) ^ 2 := by
    rw [sq]; ring
  have p4 : 4 < (r + 2) ^ 2 := by nlinarith
  have half : |((2 * r + 2) / (r + 2)) ^ 2 - 2| = |r ^ 2 - 2| * (2 / (r + 2) ^ 2) := by
    rw [sq', abs_div, abs_mul, abs_of_pos (zero_lt_two' K), abs_of_pos (by linarith : 0 < (r + 2) ^ 2)]
    ring
  have lt : 2 / (r + 2) ^ 2 < 1 / 2 := by
    rw [div_lt_div_iff₀ (by linarith) two_pos]; linarith
  refine ⟨by field_simp, d, sq', up, fun h => ⟨pos, down h⟩, ?_, fun h => ?_⟩
  · rw [half, div_eq_mul_one_div |r ^ 2 - 2|]
    exact mul_le_mul_of_nonneg_left lt.le (abs_nonneg _)
  · rw [half, div_eq_mul_one_div |r ^ 2 - 2|]
    exact mul_lt_mul_of_pos_left lt (abs_pos.2 (sub_ne_zero.2 h))

end Arche.Developments.MissingBorder.Claim4
