import Arche.Lessons.Rings.PrimeIdeals
import Mathlib.RingTheory.PrincipalIdealDomain

set_option autoImplicit false

namespace Arche.Developments.WhatIsAValue.Claim3

/-!
Certificate for the claim `m3` of `dev.ring.points.first.what-is-a-value`, stated in "A point is a way to read off values", about the prime ideals of the integers.
-/

open Ideal

/-- The ideal of the multiples of `n` is prime exactly if `n` is `0` or a prime number. -/
theorem prime_iff (n : ℕ) : (span {(n : ℤ)}).IsPrime ↔ n = 0 ∨ n.Prime := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using (PrimeIdeals.zero (R := ℤ)).1 inferInstance
  · rw [PrimeIdeals.integers n hn]
    exact ⟨Or.inr, fun h => h.resolve_left hn.ne'⟩

/-- Every ideal of the integers consists of the multiples of a natural number. -/
theorem ideal_eq (I : Ideal ℤ) : ∃ n : ℕ, I = span {(n : ℤ)} := by
  obtain ⟨m, hm⟩ := (IsPrincipalIdealRing.principal I).principal
  refine ⟨m.natAbs, hm.trans ?_⟩
  ext x
  change x ∈ span {m} ↔ _
  rw [mem_span_singleton, mem_span_singleton, Int.natAbs_dvd]

/-- The claim `m3`. -/
theorem certificate :
    (∀ n : ℕ, (span {(n : ℤ)}).IsPrime ↔ n = 0 ∨ n.Prime) ∧
    ∀ P : Ideal ℤ, P.IsPrime → ∃ n : ℕ, (n = 0 ∨ n.Prime) ∧ P = span {(n : ℤ)} := by
  refine ⟨prime_iff, fun P hP => ?_⟩
  obtain ⟨n, rfl⟩ := ideal_eq P
  exact ⟨n, (prime_iff n).1 hP, rfl⟩

end Arche.Developments.WhatIsAValue.Claim3
