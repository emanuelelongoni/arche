import Mathlib.RingTheory.Ideal.Span
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.WhatOddPrimesKnow.Claim2

/-!
Certificate for the claim `m2` of `dev.ring.spec.touching.what-odd-primes-know`, stated in the pause
on `(6)`. The ideal `(n)` of the integers is `Ideal.span {n}`, the set of all multiples of `n`.
-/

/-- The claim `m2`. -/
theorem certificate :
    -- every element of (2) and (3) lies in (6)
    (∀ x : ℤ, x ∈ Ideal.span {(2 : ℤ)} → x ∈ Ideal.span {(3 : ℤ)} → x ∈ Ideal.span {(6 : ℤ)}) ∧
    -- 2 lies in (2) and not in (6)
    ((2 : ℤ) ∈ Ideal.span {(2 : ℤ)} ∧ (2 : ℤ) ∉ Ideal.span {(6 : ℤ)}) ∧
    -- 3 lies in (3) and not in (6)
    ((3 : ℤ) ∈ Ideal.span {(3 : ℤ)} ∧ (3 : ℤ) ∉ Ideal.span {(6 : ℤ)}) := by
  simp only [Ideal.mem_span_singleton]
  refine ⟨fun x h2 h3 => by omega, by decide, by decide⟩

end Arche.Developments.WhatOddPrimesKnow.Claim2
