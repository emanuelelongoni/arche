import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.GlueThreeWays.Claim2

/-!
Certificate for the claim `m2` of `dev.ring.spec.glue.three-ways`, the first pause.
-/

/-- The claim `m2`. The second part is the reason that the reading gives: an integer that is congruent
to `1` modulo every odd prime is `1`. -/
theorem certificate :
    (¬ ∃ n : ℤ, Even n ∧ ∀ p : ℕ, p.Prime → Odd p → n ≡ 1 [ZMOD p]) ∧
    (∀ n : ℤ, (∀ p : ℕ, p.Prime → Odd p → n ≡ 1 [ZMOD p]) → n = 1) := by
  have key : ∀ n : ℤ, (∀ p : ℕ, p.Prime → Odd p → n ≡ 1 [ZMOD p]) → n = 1 := by
    intro n h
    obtain ⟨p, hle, hp⟩ := Nat.exists_infinite_primes ((n - 1).natAbs + 3)
    have hd := (h p hp (hp.odd_of_ne_two (by omega))).symm.dvd
    have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by rw [Int.natAbs_natCast]; omega)
    omega
  refine ⟨?_, key⟩
  rintro ⟨n, he, h⟩
  rw [key n h] at he
  exact absurd he (by decide)

end Arche.Developments.GlueThreeWays.Claim2
