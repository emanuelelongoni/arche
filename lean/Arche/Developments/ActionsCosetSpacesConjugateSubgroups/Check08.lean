import Mathlib.GroupTheory.SpecificGroups.Alternating.KleinFour
import Arche.Lessons.Actions.CompareStabilisers

namespace Arche.Developments.ActionsCosetSpacesConjugateSubgroups.Check08
open Arche.Lessons.Actions.CompareStabilisers MulAction

open Subgroup
abbrev A := alternatingGroup (Fin 4)
def t : A := ⟨Equiv.swap 0 1 * Equiv.swap 2 3, by simp [A, Equiv.Perm.mem_alternatingGroup]⟩
def u : A := ⟨Equiv.swap 0 1 * Equiv.swap 1 2, by simp [A, Equiv.Perm.mem_alternatingGroup]⟩

def occurs (n : ℕ) := ∃ X : Action.{0,0} A, Nat.card X.space = n

theorem certificate : occurs 1 ∧ ¬ occurs 2 ∧ occurs 3 ∧ occurs 4 ∧ occurs 6 ∧ occurs 12 := by
  have card : Nat.card A = 12 := by
    unfold A
    rw [nat_card_alternatingGroup,Nat.card_fin]
    decide
  have yes (H : Subgroup A) (n : ℕ) (h : H.index = n) : occurs n :=
    ⟨cosets H,H.index_eq_card.symm.trans h⟩
  refine ⟨yes ⊤ _ index_top, ?_, yes (alternatingGroup.kleinFour (Fin 4)) _ ?_,
    yes (zpowers u) _ ?_, yes (zpowers t) _ ?_, yes ⊥ _ (index_bot.trans card)⟩
  · rintro ⟨X,h⟩
    obtain ⟨x⟩ := X.inhabited
    obtain ⟨e,_⟩ := model x
    let H := stabilizer A x
    have hi : H.index = 2 := H.index_eq_card.trans ((Nat.card_congr e).trans h)
    have top : ⊤ ≤ H := by
      rw [← alternatingGroup.closure_isThreeCycles_eq_top, closure_le]
      intro g hg
      have ht : Equiv.Perm.IsThreeCycle (g : Equiv.Perm (Fin 4)) := hg
      have cube : g ^ 3 = 1 := by
        apply Subtype.ext
        change (g.val ^ 3 : Equiv.Perm (Fin 4)) = 1
        rw [← ht.orderOf, pow_orderOf_eq_one]
      have hm := H.mul_mem (H.inv_mem (sq_mem_of_index_two hi g))
        (show g ^ 3 ∈ H by rw [cube]; exact H.one_mem)
      rwa [pow_succ g 2, inv_mul_cancel_left] at hm
    rw [top_unique top,index_top] at hi
    contradiction
  · rw [index_eq_card_div, card, alternatingGroup.kleinFour_card_of_card_eq_four (Nat.card_fin 4)]
  · rw [index_eq_card_div, card, Nat.card_zpowers,
      show orderOf u = 3 from orderOf_eq_prime (by decide) (by decide)]
  · rw [index_eq_card_div, card, Nat.card_zpowers,
      show orderOf t = 2 from orderOf_eq_prime (by decide) (by decide)]
#print axioms certificate

end Arche.Developments.ActionsCosetSpacesConjugateSubgroups.Check08
