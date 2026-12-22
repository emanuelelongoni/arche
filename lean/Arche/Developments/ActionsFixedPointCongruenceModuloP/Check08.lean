import Mathlib.GroupTheory.PGroup
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.Group.Fin.Basic

namespace Arche.Developments.ActionsFixedPointCongruenceModuloP.Check08
open MulAction

-- Generator 1 exchanges the two labels.
def flip (k : Fin 8) (x : Fin 2) : Fin 2 := x + ⟨k.val % 2, by omega⟩

def swaps : Prop := (∀ x, flip 0 x = x) ∧ (∀ i j x, flip (i+j) x = flip i (flip j x)) ∧
  (∀ x, flip 1 x ≠ x) ∧ (Finset.univ.filter fun x => ∀ k, flip k x = x).card = 0 ∧
  (Finset.univ.image fun k => flip k 0).card = 2

instance : Decidable swaps := by unfold swaps; infer_instance

theorem certificate (G X : Type*) [Group G] [MulAction G X] [Finite X] :
    (Nat.card G = 8 → Nat.card (fixedPoints G X) ≡ Nat.card X [MOD 2]) ∧
    (Fintype.card (Fin 8) = 8 ∧ swaps ∧ (¬ 0 ≡ 2 [MOD 4]) ∧
      (¬ 0 ≡ 2 [MOD 8]) ∧ (¬ 0 ≡ 2 [MOD 3])) := by
  refine ⟨fun h => ?_, by decide +kernel⟩
  exact ((IsPGroup.of_card (p := 2) (n := 3) h).card_modEq_card_fixedPoints X).symm

#print axioms certificate
end Arche.Developments.ActionsFixedPointCongruenceModuloP.Check08
