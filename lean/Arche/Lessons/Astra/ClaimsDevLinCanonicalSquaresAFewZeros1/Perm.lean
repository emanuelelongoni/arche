import Arche.Lessons.Permutations.OrderAndCycleType

namespace Arche.Lessons.Astra.ClaimsDevLinCanonicalSquaresAFewZeros1.Perm

open Arche.Lessons.Permutations.OrderAndCycleType

/-- Fixed points do not appear in cycleType, but their length is odd. -/
theorem m4 {X : Type*} [Fintype X] [DecidableEq X] (τ : Equiv.Perm X) :
    (∃ σ : Equiv.Perm X, τ = σ ^ 2) ↔
      ∀ m : ℕ, Even m → Even (τ.cycleType.count m) := by
  constructor
  · rintro ⟨σ, rfl⟩ m hm
    rcases Nat.eq_zero_or_pos m with rfl | pos
    · exact orderCycleTypeSquareNecessity σ 0 hm
    -- Every cycle of length 2m gives two cycles of length m.
    rw [orderCycleTypeSquareEvenLengthCount σ m pos hm]
    exact even_two_mul _
  · intro counts
    -- Take powers on odd cycles and interleave paired cycles of even length.
    obtain ⟨σ, hσ⟩ := orderCycleTypeSquareSufficiency τ counts
    exact ⟨σ, hσ.symm⟩

end Arche.Lessons.Astra.ClaimsDevLinCanonicalSquaresAFewZeros1.Perm
