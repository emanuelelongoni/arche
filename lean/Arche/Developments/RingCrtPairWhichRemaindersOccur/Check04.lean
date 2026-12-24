import Mathlib.Data.Int.GCD

namespace Arche.Developments.RingCrtPairWhichRemaindersOccur.Check04

/-- `17` is the only integer from `0` to `34` with remainder `2` on division by `5` and
remainder `3` on division by `7`. -/
theorem certificate :
    ∀ n : ℤ, 0 ≤ n → n ≤ 34 → ((n % 5 = 2 ∧ n % 7 = 3) ↔ n = 17) := by
  intro n _ _
  omega

#print axioms certificate
end Arche.Developments.RingCrtPairWhichRemaindersOccur.Check04
