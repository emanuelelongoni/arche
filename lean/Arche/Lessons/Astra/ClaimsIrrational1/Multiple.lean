import Mathlib

namespace Arche.Lessons.Astra.ClaimsIrrational1.Multiple

/-- Mathlib proves the stronger lower bound with an extra factor n,
by divisibility of the central binomial expression. -/
theorem certificate (n : ℕ) (hn : 1 ≤ n) :
    4 ^ n ≤ Nat.lcmUpto (2*n+1) := by
  exact (Nat.le_mul_of_pos_left _ hn).trans (Chebyshev.mul_four_pow_le_lcmUpto (Nat.ne_of_gt hn))

end Arche.Lessons.Astra.ClaimsIrrational1.Multiple
