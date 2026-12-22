import Mathlib.Data.Int.GCD
import Mathlib.Tactic.NormNum

namespace Arche.Developments.RingCrtPairWhichRemaindersOccur.Check03

/-- `21p - 20q` is `q` modulo `7` and `p` modulo `4`, not the other way round, and `26` is the
only integer from `0` to `27` that is `5` modulo `7` and `2` modulo `4`. -/
theorem certificate :
    -- blank 1 is `q`, blank 2 is `p`
    (∀ p q : ℤ, (21 * p - 20 * q) % 7 = q % 7 ∧ (21 * p - 20 * q) % 4 = p % 4) ∧
    -- blank 1 is not `p`
    ¬ (∀ p q : ℤ, (21 * p - 20 * q) % 7 = p % 7) ∧
    -- blank 2 is not `q`
    ¬ (∀ p q : ℤ, (21 * p - 20 * q) % 4 = q % 4) ∧
    -- blank 3 is `26`, so it is neither `9` nor `19`
    (∀ n : ℤ, 0 ≤ n → n ≤ 27 → ((n % 7 = 5 ∧ n % 4 = 2) ↔ n = 26)) := by
  refine ⟨fun p q => by omega, fun h => ?_, fun h => ?_, fun n _ _ => by omega⟩
  · have := h 1 0
    omega
  · have := h 0 1
    omega

#print axioms certificate
end Arche.Developments.RingCrtPairWhichRemaindersOccur.Check03
