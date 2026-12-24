import Mathlib

/-!
Lemmas that more than one file of this folder uses.
-/

namespace Arche.Lessons.HilbertSpaces.Shared

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- `‖S^k‖ ≤ ‖S‖^k`, for `k = 0` and for the space `0` too. -/
lemma normPow (S : H →L[ℂ] H) (k : ℕ) : ‖S ^ k‖ ≤ ‖S‖ ^ k := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero]
    exact ContinuousLinearMap.norm_id_le
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg _))

end Arche.Lessons.HilbertSpaces.Shared
