import Arche.Developments.MissingBorder.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic

set_option autoImplicit false

namespace Arche.Developments.MissingBorder.Claim11

/-!
Certificate for the claim `m11` of `dev.ana.line.supremum.the-missing-border`, stated in the last proof of
the reading, with 3 in the place of 2.
-/

/-- The claim `m11`. The proof of `s² = 3` is `sq_of_isLUB` in `Basic.lean`: the step moves the
bound. -/
theorem certificate :
    -- a third of a sheet of `r` by 1 has the sides 1 and `r/3`; this is assumed, and the quotient is
    -- calculated. It is the ratio of the long side to the short one for `1 ≤ r ≤ 3`.
    (∀ r : ℝ, 0 < r → 1 / (r / 3) = 3 / r) ∧
    -- the step
    (∀ r : ℝ, 0 < r →
      (3 * r + 3) / (r + 3) - r = (3 - r ^ 2) / (r + 3) ∧
      ((3 * r + 3) / (r + 3)) ^ 2 - 3 = 6 * (r ^ 2 - 3) / (r + 3) ^ 2 ∧
      (r ^ 2 < 3 → r < (3 * r + 3) / (r + 3) ∧ ((3 * r + 3) / (r + 3)) ^ 2 < 3) ∧
      (3 < r ^ 2 → (3 * r + 3) / (r + 3) < r ∧ 3 < ((3 * r + 3) / (r + 3)) ^ 2)) ∧
    -- the set contains 1 and has the upper bound 2
    (1 ∈ {x : ℝ | 0 < x ∧ x ^ 2 < 3} ∧ 2 ∈ upperBounds {x : ℝ | 0 < x ∧ x ^ 2 < 3}) ∧
    -- its least upper bound is positive and has the square 3
    (IsLUB {x : ℝ | 0 < x ∧ x ^ 2 < 3} (sSup {x : ℝ | 0 < x ∧ x ^ 2 < 3}) ∧
      0 < sSup {x : ℝ | 0 < x ∧ x ^ 2 < 3} ∧ sSup {x : ℝ | 0 < x ∧ x ^ 2 < 3} ^ 2 = 3) := by
  have three : (1 : ℝ) < 3 := by norm_num
  have one := one_mem_lower three
  have two : (2 : ℝ) ∈ upperBounds (lower 3) := upper_bound two_pos (by norm_num)
  have lub : IsLUB (lower (3 : ℝ)) (sSup (lower 3)) := isLUB_csSup ⟨1, one⟩ ⟨2, two⟩
  refine ⟨fun r hr => by field_simp, fun r hr => ?_, ⟨one, two⟩, lub,
    one_pos.trans_le (lub.1 one), sq_of_isLUB three lub⟩
  rw [← step_three]
  refine ⟨step_sub three hr, ?_, step_up three hr, step_down three hr⟩
  rw [step_sq_sub three hr]
  norm_num

end Arche.Developments.MissingBorder.Claim11
