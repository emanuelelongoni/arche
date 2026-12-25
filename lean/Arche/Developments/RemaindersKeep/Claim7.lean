import Arche.Developments.RemaindersKeep.Claim1

set_option autoImplicit false

namespace Arche.Developments.RemaindersKeep.Claim7

/-!
Certificate for the claim `m7` of `dev.nt.division.linear-congruence.what-remainders-keep`,
stated in the problem "Three tests in one".

The value of a list of blocks in base 1000, the alternating sum and the blocks of a natural number
are defined as `value`, `alternating` and `digits` in the certificate of `m1`.
-/

open Claim1

/-- The claim `m7`. -/
theorem certificate :
    -- `B₀ + 1000 B₁ + 1000² B₂ + ...` is congruent to `B₀ - B₁ + B₂ - ...` modulo 1001
    (∀ B : List ℤ, value 1000 B ≡ alternating B [ZMOD 1001]) ∧
    (1001 = 7 * 11 * 13) ∧
    -- so also modulo 7, 11 and 13
    (∀ B : List ℤ, value 1000 B ≡ alternating B [ZMOD 7] ∧ value 1000 B ≡ alternating B [ZMOD 11] ∧
      value 1000 B ≡ alternating B [ZMOD 13]) ∧
    -- the blocks of a natural number have this number as their value
    (∀ N : ℕ, value 1000 (digits 1000 N) = N) ∧
    -- the example: the blocks, their alternating sum, and the three divisors
    (digits 1000 2027025 = [25, 27, 2] ∧ alternating [25, 27, 2] = 0) ∧
    (7 ∣ 2027025 ∧ 11 ∣ 2027025 ∧ 13 ∣ 2027025) := by
  refine ⟨value_modEq_alternating (by norm_num), by norm_num, fun B =>
    ⟨value_modEq_alternating (by norm_num) B, value_modEq_alternating (by norm_num) B,
      value_modEq_alternating (by norm_num) B⟩,
    fun N => by exact_mod_cast value_digits 1000 N, ⟨by simp [digits], ?_⟩, by norm_num⟩
  simp [alternating_cons, alternating_nil]

end Arche.Developments.RemaindersKeep.Claim7
