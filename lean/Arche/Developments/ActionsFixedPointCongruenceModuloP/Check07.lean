import Mathlib.GroupTheory.PGroup
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.Group.Fin.Basic

namespace Arche.Developments.ActionsFixedPointCongruenceModuloP.Check07
open MulAction

abbrev S := Equiv.Perm (Fin 3)

theorem triangle : Nat.card S = 6 ∧ Nat.card (fixedPoints S (Fin 3)) = 0 := by
  constructor
  · rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; rfl
  · have empty : fixedPoints S (Fin 3) = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨y, hy⟩ := exists_ne x
      have h : Equiv.swap x y x = x := hx (Equiv.swap x y)
      exact hy (by simpa using h)
    simp [empty]

-- Generator 1 exchanges the two labels.
def flip (k : Fin 6) (x : Fin 2) : Fin 2 := x + ⟨k.val % 2, by omega⟩

def swaps : Prop := (∀ x, flip 0 x = x) ∧ (∀ i j x, flip (i+j) x = flip i (flip j x)) ∧
  (∀ x, flip 1 x ≠ x) ∧ (Finset.univ.filter fun x => ∀ k, flip k x = x).card = 0 ∧
  (Finset.univ.image fun k => flip k 0).card = 2

instance : Decidable swaps := by unfold swaps; infer_instance

theorem certificate :
    (Nat.card S = 6 ∧ Nat.card (fixedPoints S (Fin 3)) = 0) ∧
    (¬ 0 ≡ 3 [MOD 2]) ∧ 0 ≡ 3 [MOD 3] ∧
    (Fintype.card (Fin 6) = 6 ∧ (∀ x : Fin 6, 1 + x ≠ x) ∧ 0 ≡ 6 [MOD 2]) ∧
    swaps ∧ (¬ 0 ≡ 2 [MOD 3]) ∧ 0 ≡ 2 [MOD 2] :=
  ⟨triangle, by decide +kernel⟩

#print axioms certificate
end Arche.Developments.ActionsFixedPointCongruenceModuloP.Check07
