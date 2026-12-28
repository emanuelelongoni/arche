import Arche.Lessons.Astra.SolvableOrdersAndSymmetricGroups1.Symmetric

/-! The commutators of permutations, including what happens on further rounds. -/

namespace Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain2.Sizes

open Equiv Subgroup
open Arche.Lessons.Astra.SolvableOrdersAndSymmetricGroups1.Symmetric

/-- Count the *subgroup generated* by commutators, separately from any assertion
that a particular permutation is itself one commutator. -/
theorem howMuchIsLeft :
    Nat.card (commutator (Perm (Fin 3))) = 3 ∧
    Nat.card (commutator (Perm (Fin 4))) = 12 ∧
    Nat.card (commutator (Perm (Fin 5))) = 60 ∧
    Subgroup.derivedSeries (Perm (Fin 3)) 2 = ⊥ ∧
    Subgroup.derivedSeries (Perm (Fin 4)) 3 = ⊥ ∧
    ∀ k : ℕ, Subgroup.derivedSeries (Perm (Fin 5)) (k + 1) = alternatingGroup (Fin 5) ∧
      Nat.card (Subgroup.derivedSeries (Perm (Fin 5)) (k + 1)) = 60 := by
  -- The product of two overlapping swaps, up to orientation, is their commutator.
  -- Thus the generated group contains every three-cycle and is contained in Aₙ.
  have count (n : ℕ) [Nontrivial (Fin n)] : Nat.card (commutator (Perm (Fin n))) = n.factorial / 2 := by
    rw [throughSwaps, A, nat_card_alternatingGroup, Nat.card_fin]
  refine ⟨(count 3).trans (by decide), (count 4).trans (by decide),
    (count 5).trans (by decide), (small (n := 3) (by decide)).1,
    (small (n := 4) (by decide)).1, fun k => ?_⟩
  have stable := (stalls (n := 5) (by decide)).1 k
  refine ⟨stable, ?_⟩
  rw [stable, A, nat_card_alternatingGroup, Nat.card_fin]
  decide

end Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain2.Sizes
