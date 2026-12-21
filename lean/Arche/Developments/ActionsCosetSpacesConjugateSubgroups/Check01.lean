import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.GroupAction.Basic
import Arche.Lessons.Actions.CompareStabilisers

namespace Arche.Developments.ActionsCosetSpacesConjugateSubgroups.Check01
open Arche.Lessons.Actions.CompareStabilisers MulAction

abbrev P := Equiv.Perm (Fin 3)
def I := stabilizer P (2 : Fin 3) ⊓ stabilizer P (0 : Fin 3)

theorem certificate {G : Type*} [Group G] (X : Action G) (x : X.space) (g : G) :
    Same (cosets (stabilizer G x)) X ∧ Same (cosets (stabilizer G (g • x))) X ∧
    stabilizer G (g • x) = (stabilizer G x).map (MulAut.conj g).toMonoidHom ∧
    Same (cosets ((stabilizer G x).map (MulAut.conj g).toMonoidHom)) X ∧
    IsPretransitive P (Fin 3) ∧ (Equiv.swap (2 : Fin 3) 0) 2 = 0 ∧
    I = ⊥ ∧ Nat.card (P ⧸ I) = 6 ∧ ¬ Nonempty ((P ⧸ I) ≃ Fin 3) := by
  have hi : I = ⊥ := by
    ext p
    change (p 2 = 2 ∧ p 0 = 0) ↔ p = 1
    exact (by decide : ∀ q : P, (q 2 = 2 ∧ q 0 = 0) ↔ q = 1) p
  have hc : Nat.card (P ⧸ I) = 6 := by
    rw [← I.index_eq_card, hi, Subgroup.index_bot]
    norm_num [P,Nat.card_eq_fintype_card,Fintype.card_perm,Nat.factorial]
  have h := stabilizer_smul_eq_stabilizer_map_conj g x
  refine ⟨model x, model _, h, by rw [← h]; exact model _, ?_, by decide, hi, hc, ?_⟩
  · exact ⟨fun i j => ⟨Equiv.swap i j, Equiv.swap_apply_left i j⟩⟩
  · rintro ⟨e⟩
    have := Nat.card_congr e
    rw [hc,Nat.card_fin] at this
    contradiction
#print axioms certificate

end Arche.Developments.ActionsCosetSpacesConjugateSubgroups.Check01
