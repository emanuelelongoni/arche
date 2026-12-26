import Mathlib.NumberTheory.DiophantineApproximation.Basic

set_option autoImplicit false

namespace Arche.Developments.NeverAgain.Claim2

/-!
Certificate for the claim `m2` of `dev.ring.gauss.directions.never-again`, the pause on coming near.
-/

/-- The claim `m2`: some integer `k` has a distance less than `1/N` from `n t`. The last part says that
Mathlib's `round (n t)` is the nearest integer, so the distance from it is the one of the claim. -/
theorem certificate (t : ℝ) (N : ℕ) (hN : 1 ≤ N) :
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ N ∧ |n * t - round (n * t)| < 1 / N ∧
      ∀ k : ℤ, |n * t - round (n * t)| ≤ |n * t - k| := by
  obtain ⟨n, h0, hn, h⟩ := Real.exists_nat_abs_mul_sub_round_le t hN
  have : (0 : ℝ) < N := by exact_mod_cast hN
  exact ⟨n, h0, hn, h.trans_lt (one_div_lt_one_div_of_lt this (by linarith)), round_le _⟩

end Arche.Developments.NeverAgain.Claim2
