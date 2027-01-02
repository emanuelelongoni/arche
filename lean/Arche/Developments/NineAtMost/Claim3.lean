import Arche.Lessons.Next.N1Cancel.FiniteRings

set_option autoImplicit false

namespace Arche.Developments.NineAtMost.Claim3

/-!
Certificate for the claim `m3` of `dev.ring.cancel.few-divisors.nine-at-most`, stated in the section
"One small accident". It uses the certificate of the proof atom `ring.cancel.few-divisors.proof`.

`Set.ncard` counts a finite set and is `0` for an infinite one, so `ncard = n` with `n ≥ 1` says that
there are exactly `n` elements.
-/

open Arche.Lessons.Next.N1Cancel.FiniteRings

universe u

/-- The claim `m3`. -/
theorem certificate :
    -- exactly `n ≥ 1` left zero divisors, or exactly `n ≥ 1` right zero divisors; the ring is not
    -- assumed to be finite or commutative
    (∀ (R : Type u) [Ring R] (n : ℕ), 1 ≤ n →
      ({a : R | IsLeftZeroDivisor a}.ncard = n ∨ {a : R | IsRightZeroDivisor a}.ncard = n) →
        Finite R ∧ Nat.card R ≤ (n + 1) ^ 2) ∧
    -- the ring `ℤ/p²` has `p²` elements and exactly `p - 1` zero divisors, the `k p` with `0 < k < p`
    (∀ p : ℕ, p.Prime →
      Nat.card (ZMod (p ^ 2)) = p ^ 2 ∧
      {a : ZMod (p ^ 2) | IsLeftZeroDivisor a} =
        {a | ∃ k : ℕ, 0 < k ∧ k < p ∧ a = ((k * p : ℕ) : ZMod (p ^ 2))} ∧
      {a : ZMod (p ^ 2) | IsRightZeroDivisor a} = {a : ZMod (p ^ 2) | IsLeftZeroDivisor a} ∧
      {a : ZMod (p ^ 2) | IsLeftZeroDivisor a}.ncard = p - 1) ∧
    -- an infinite ring with a zero divisor on one side has infinitely many on this side
    (∀ (R : Type u) [Ring R] [Infinite R],
      ((∃ a : R, IsLeftZeroDivisor a) → {a : R | IsLeftZeroDivisor a}.Infinite) ∧
      ((∃ a : R, IsRightZeroDivisor a) → {a : R | IsRightZeroDivisor a}.Infinite)) := by
  obtain ⟨h1, h2, h3⟩ := few_divisors.{u}
  refine ⟨fun R _ n hn h => h.elim (h1 R n hn).1 (h1 R n hn).2, fun p hp => ?_, fun R _ _ => ?_⟩
  · obtain ⟨e1, e2, e3, -⟩ := h3 p hp
    refine ⟨Nat.card_zmod _, ?_, e2, e3⟩
    rw [e1]
    ext a
    constructor
    · rintro ⟨k, ⟨hk1, hk2⟩, rfl⟩
      exact ⟨k, hk1, by have := hp.pos; omega, rfl⟩
    · rintro ⟨k, hk1, hk2, rfl⟩
      exact ⟨k, ⟨hk1, by omega⟩, rfl⟩
  · exact ⟨fun ⟨a, ha⟩ => (h2 R).1.resolve_left (Set.ne_empty_iff_nonempty.mpr ⟨a, ha⟩),
      fun ⟨a, ha⟩ => (h2 R).2.resolve_left (Set.ne_empty_iff_nonempty.mpr ⟨a, ha⟩)⟩

end Arche.Developments.NineAtMost.Claim3
