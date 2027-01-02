import Mathlib.GroupTheory.GroupAction.MultipleTransitivity

namespace Arche.Lessons.Astra.PermutationsGrpPermutations1.Stabiliser

open MulAction SubMulAction

/-- Restrict full tuples to singletons, then apply the stabiliser criterion.
The library proof orders the distinguished coordinate last (equivalently,
reverse both tuples). It appends a in the forward implication and composes
the two transports with the stabiliser element in the reverse implication. -/
theorem certificate (G : Type*) [Group G] {X : Type*} [MulAction G X]
    (k : ℕ) (hk : 2 ≤ k) (size : k ≤ ENat.card X) (a : X) :
    IsMultiplyPretransitive G X k ↔ IsPretransitive G X ∧
      IsMultiplyPretransitive (stabilizer G a) (ofStabilizer G a) (k-1) := by
  cases k with
  | zero => omega
  | succ n =>
    constructor
    · intro full
      have trans : IsPretransitive G X := is_one_pretransitive_iff.mp
        (isMultiplyPretransitive_of_le' (by omega : 1 ≤ n+1) size)
      exact ⟨trans, ofStabilizer.isMultiplyPretransitive.mp full⟩
    · rintro ⟨trans,rest⟩
      exact ofStabilizer.isMultiplyPretransitive.mpr rest

end Arche.Lessons.Astra.PermutationsGrpPermutations1.Stabiliser
