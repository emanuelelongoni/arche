import Arche.Developments.ActionsCosetSpacesConjugateSubgroups.Check09
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Arche.Lessons.Actions.CompareStabilisers

namespace Arche.Developments.ActionsCosetSpacesConjugateSubgroups.Check06
open Arche.Lessons.Actions.CompareStabilisers MulAction

open Arche.Developments.ActionsCosetSpacesConjugateSubgroups.Check09
abbrev P := Equiv.Perm (Fin 3)
def L := stabilizer P (2 : Fin 3)
def M := stabilizer P (0 : Fin 3)
def a : P := Equiv.swap 0 2 * Equiv.swap 1 2
def t : P := Equiv.swap 0 1

universe u

theorem certificate {G : Type u} [Group G] (S T : Subgroup G) :
    (Iso G (G ⧸ S) (G ⧸ T) ↔ ∃ b, Conj S T b) ∧
    (∀ b, Conj S T b → ∃ f : (G ⧸ S) ≃ (G ⧸ T),
      (∀ g : G, f ↑g = ↑(g*b)) ∧ ∀ (g : G) x, f (g • x) = g • f x) ∧
    Function.Bijective (classify G) ∧
    (∀ X : Action.{u,u} G, classify G (Quotient.mk _ S) = Quotient.mk _ X →
      ∀ n : Cardinal.{u}, Cardinal.mk X.space = n ↔ Cardinal.mk (G ⧸ S) = n) ∧
    (Nonempty (H ≃* K) ∧ H.index = K.index ∧ ¬ Iso D (D ⧸ K) (D ⧸ H)) ∧
    (Conj L M a ∧ (↑(1 : P) : P ⧸ L) = ↑t ∧
      (↑(1 : P) : P ⧸ M) ≠ ↑t ∧ (↑a : P ⧸ M) ≠ ↑(a*t)) ∧
    Nat.card (alternatingGroup (Fin 3)) = 3 ∧ (alternatingGroup (Fin 3)).index = 2 := by
  obtain ⟨h,k,i,_,_,_,_,_,no,_⟩ :=
    Arche.Developments.ActionsCosetSpacesConjugateSubgroups.Check09.certificate
  refine ⟨criterion S T, fun b hb => ⟨s3 hb,fun _ => rfl,equivariant hb⟩,
    s5,s6 S,⟨i,h.trans k.symm,no⟩,⟨?_,?_,?_,?_⟩,?_,alternatingGroup.index_eq_two⟩
  · exact (by decide : ∀ x : P, x 2 = 2 ↔ (a⁻¹*x*a) 0 = 0)
  · rw [QuotientGroup.eq, inv_one, one_mul]
    exact (by decide : t 2 = 2)
  · rw [ne_eq,QuotientGroup.eq, inv_one, one_mul]
    exact (by decide : t 0 ≠ 0)
  · rw [ne_eq,QuotientGroup.eq, inv_mul_cancel_left]
    exact (by decide : t 0 ≠ 0)
  · rw [nat_card_alternatingGroup,Nat.card_fin]
    decide
#print axioms certificate

end Arche.Developments.ActionsCosetSpacesConjugateSubgroups.Check06
