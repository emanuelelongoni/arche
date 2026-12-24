import Mathlib.Data.Int.GCD
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Arche.Developments.RingCrtPairWhichRemaindersOccur.Check02

/-- The common multiples of `12` and `18` are the multiples of `36`. -/
theorem common_multiples (x : ℤ) : (12 ∣ x ∧ 18 ∣ x) ↔ 36 ∣ x := by omega

/-- Two integers with these remainders differ by a common multiple, and `-7` is one of them. -/
theorem solutions (x : ℤ) : (x % 12 = 5 ∧ x % 18 = 11) ↔ ∃ k : ℤ, x = -7 + 36 * k := by
  have h : (x % 12 = 5 ∧ x % 18 = 11) ↔ 12 ∣ x - -7 ∧ 18 ∣ x - -7 := by omega
  rw [h, common_multiples]
  exact exists_congr fun k => ⟨fun e => by omega, fun e => by omega⟩

/-- `29` is the only integer from `0` to `35` with remainder `5` on division by `12` and remainder
`11` on division by `18`. The solutions are the numbers `-7 + 36k`, and `17` is not one of them. -/
theorem certificate :
    -- the answer
    (∀ n : ℤ, 0 ≤ n → n ≤ 35 → ((n % 12 = 5 ∧ n % 18 = 11) ↔ n = 29)) ∧
    -- the explanation: the splitting `i = 12`, `j = -18`, and `x = r - i = s + j`
    ((5 - 11 : ℤ) = -6 ∧ (-6 : ℤ) = 12 - 18 ∧ (5 - 12 : ℤ) = -7 ∧ (11 - 18 : ℤ) = -7) ∧
    -- all solutions
    (∀ x : ℤ, (12 ∣ x ∧ 18 ∣ x) ↔ 36 ∣ x) ∧
    (∀ x : ℤ, (x % 12 = 5 ∧ x % 18 = 11) ↔ ∃ k : ℤ, x = -7 + 36 * k) ∧
    ((29 : ℤ) = 2 * 12 + 5 ∧ (29 : ℤ) = 18 + 11) ∧
    -- the wrong sign: `17` is right modulo `12` and wrong modulo `18`
    ((5 + 12 : ℤ) = 17 ∧ (17 : ℤ) % 12 = 5 ∧ (17 : ℤ) % 18 = 17 ∧ (17 : ℤ) % 18 ≠ 11) := by
  refine ⟨fun n h0 h1 => ?_, by norm_num, common_multiples, solutions, by norm_num, by norm_num⟩
  rw [solutions]
  constructor
  · rintro ⟨k, rfl⟩
    omega
  · rintro rfl
    exact ⟨1, by norm_num⟩

#print axioms certificate
end Arche.Developments.RingCrtPairWhichRemaindersOccur.Check02
