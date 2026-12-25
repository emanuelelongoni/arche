import Arche.Lessons.Next.N1Cancel.FiniteRings
import Mathlib.Algebra.Ring.Prod

set_option autoImplicit false

namespace Arche.Developments.NineAtMost.Claim1

/-!
Certificate for the claim `m1` of `dev.ring.cancel.few-divisors.nine-at-most`, stated in the section
"One small accident".

The ring of the pairs `(k, r)` of an integer and a bit is `ℤ × ZMod 2`, with sums and products taken
place by place.
-/

open Arche.Lessons.Next.N1Cancel.FiniteRings

/-- The left zero divisors among the pairs. -/
theorem left_iff (z : ℤ × ZMod 2) :
    IsLeftZeroDivisor z ↔ (∃ k : ℤ, k ≠ 0 ∧ z = (k, 0)) ∨ z = (0, 1) := by
  have bit : ∀ r : ZMod 2, r = 0 ∨ r = 1 := by decide
  constructor
  · rintro ⟨hz, ⟨l, s⟩, hx, h⟩
    obtain ⟨k, r⟩ := z
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    simp only at h1 h2
    rcases bit r with rfl | rfl
    · exact Or.inl ⟨k, fun hk => hz (by rw [hk]; rfl), rfl⟩
    · right
      rcases mul_eq_zero.mp h1 with rfl | rfl
      · rfl
      · rw [one_mul] at h2
        exact absurd (by rw [h2]; rfl) hx
  · rintro (⟨k, hk, rfl⟩ | rfl)
    · exact ⟨fun h => hk (Prod.mk.inj h).1, (0, 1), by decide, by simp⟩
    · exact ⟨by decide, (1, 0), by decide, by decide⟩

/-- The claim `m1`. -/
theorem certificate :
    -- `(0, 1)` kills every `(k, 0)`
    (∀ k : ℤ, ((0, 1) : ℤ × ZMod 2) * (k, 0) = 0) ∧
    -- the zero divisors, on either side, are the `(k, 0)` with `k` not `0` and the pair `(0, 1)`
    (∀ z : ℤ × ZMod 2,
      IsLeftZeroDivisor z ↔ (∃ k : ℤ, k ≠ 0 ∧ z = (k, 0)) ∨ z = (0, 1)) ∧
    (∀ z : ℤ × ZMod 2, IsRightZeroDivisor z ↔ IsLeftZeroDivisor z) ∧
    -- there are infinitely many
    {z : ℤ × ZMod 2 | IsLeftZeroDivisor z}.Infinite := by
  refine ⟨fun k => by simp, left_iff, fun z => ?_, ?_⟩
  · simp only [IsLeftZeroDivisor, IsRightZeroDivisor, mul_comm z]
  · refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (((n : ℤ) + 1, 0) : ℤ × ZMod 2))
      (fun m n h => ?_) (fun n => (left_iff _).mpr (Or.inl ⟨n + 1, by omega, rfl⟩))
    have := (Prod.mk.inj h).1
    omega

end Arche.Developments.NineAtMost.Claim1
