import Mathlib
import Arche.Lessons.Permutations.OrderAndCycleType

namespace Arche.Lessons.CertFour.PermCycles.Squares

open Equiv Equiv.Perm
open Arche.Lessons.Permutations.OrderAndCycleType

/-- Source: grp.permutations.squares-in-sn.proof-square-each-cycle-then-interleave.
For even `ℓ` the multiplicity of `ℓ` in the cycle type is the number of cycles of length `ℓ`. -/
theorem squareEachCycleThenInterleave {n : ℕ} (σ : Perm (Fin n)) :
    (∃ τ : Perm (Fin n), σ = τ ^ 2) ↔
      ∀ ℓ : ℕ, Even ℓ → Even (σ.cycleType.count ℓ) := by
  constructor
  · rintro ⟨τ, rfl⟩ ℓ even
    rcases Nat.eq_zero_or_pos ℓ with rfl | pos
    · exact orderCycleTypeSquareNecessity τ 0 even
    · -- the cycles of length `ℓ` come two at a time from the cycles of `τ` of length `2ℓ`
      rw [orderCycleTypeSquareEvenLengthCount τ ℓ pos even]
      exact even_two_mul _
  · intro even
    -- odd cycles have the root `c ^ ((L+1)/2)`, pairs of even cycles are interleaved
    obtain ⟨τ, h⟩ := orderCycleTypeSquareSufficiency σ even
    exact ⟨τ, h.symm⟩

end Arche.Lessons.CertFour.PermCycles.Squares
