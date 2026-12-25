import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.TheHalfTurn.Claim4

/-!
The characteristic of a domain. The characteristic `ringChar R` of a ring `R` is the number whose
multiples are the `k` with `k 1 = 0`.
-/

/-- If a ring has the characteristic `k l` with `k, l > 1`, then `(k 1)(l 1) = 0` and neither factor is
`0`. The characteristic of an integral domain is `0` or a prime; the product need not commute for
this. The characteristic of a finite field is a prime. The ring `ℤ/2 × ℤ/2` has characteristic `2`
and zero divisors, so the reverse fails. -/
theorem certificate :
    (∀ (R : Type*) [Ring R] (k l : ℕ), 1 < k → 1 < l → ringChar R = k * l →
      (k • (1 : R)) * (l • (1 : R)) = 0 ∧ k • (1 : R) ≠ 0 ∧ l • (1 : R) ≠ 0) ∧
    (∀ (D : Type*) [Ring D] [IsDomain D], ringChar D = 0 ∨ (ringChar D).Prime) ∧
    (∀ (K : Type*) [Field K] [Finite K], (ringChar K).Prime) ∧
    ringChar (ZMod 2 × ZMod 2) = 2 ∧ ∃ x y : ZMod 2 × ZMod 2, x ≠ 0 ∧ y ≠ 0 ∧ x * y = 0 := by
  refine ⟨?_, ?_, ?_, ?_, (1, 0), (0, 1), by decide, by decide, by decide⟩
  · intro R _ k l hk hl h
    have small : ∀ m : ℕ, 1 ≤ m → m < k * l → m • (1 : R) ≠ 0 := by
      intro m h1 h2 h0
      rw [nsmul_one, ringChar.spec, h] at h0
      exact absurd (Nat.le_of_dvd h1 h0) (by omega)
    refine ⟨?_, small k (by omega) (by nlinarith), small l (by omega) (by nlinarith)⟩
    rw [nsmul_one, nsmul_one, ← Nat.cast_mul, ← h, ringChar.Nat.cast_ringChar]
  · intro D _ _
    have := ringChar.charP D
    exact (CharP.char_is_prime_or_zero D (ringChar D)).symm
  · intro K _ _
    have := ringChar.charP K
    exact (CharP.char_is_prime_or_zero K (ringChar K)).resolve_right
      (CharP.char_ne_zero_of_finite K (ringChar K))
  · refine Nat.dvd_antisymm ((ringChar.spec _ 2).mp (by decide)) ?_
    have h := ringChar.Nat.cast_ringChar (R := ZMod 2 × ZMod 2)
    exact (ZMod.natCast_eq_zero_iff _ 2).mp (congrArg Prod.fst h)

end Arche.Developments.TheHalfTurn.Claim4
