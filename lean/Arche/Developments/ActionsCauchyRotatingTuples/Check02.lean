import Mathlib.GroupTheory.PGroup

namespace Arche.Developments.ActionsCauchyRotatingTuples.Check02

open Equiv.Perm

theorem certificate (G : Type*) [Group G] [Fintype G] :
    (∀ n, Fintype.card (vectorsProdEqOne G n) = Fintype.card G ^ (n - 1)) ∧
    Fintype.card (vectorsProdEqOne (Equiv.Perm (Fin 3)) 2) = 6 ∧
    Fintype.card (vectorsProdEqOne (Equiv.Perm (Fin 3)) 3) = 36 ∧
    (Fintype.card G = 2 → Fintype.card (vectorsProdEqOne G 4) = 8) ∧
    (Fintype.card G = 5 → Fintype.card (vectorsProdEqOne G 1) = 1) := by
  refine ⟨fun n => VectorsProdEqOne.card G n, ?_, ?_, ?_, ?_⟩ <;>
    rw [VectorsProdEqOne.card]
  · rw [Fintype.card_perm, Fintype.card_fin]; decide
  · rw [Fintype.card_perm, Fintype.card_fin]; decide
  · intro h; rw [h]; decide
  · intro h; rw [h]; decide

#print axioms certificate

end Arche.Developments.ActionsCauchyRotatingTuples.Check02
