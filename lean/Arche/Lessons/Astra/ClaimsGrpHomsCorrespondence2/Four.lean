import Arche.Lessons.CertFour.PermSmall.S4ModV
import Arche.Drills.Items.SubgroupsOfAQuotient

namespace Arche.Lessons.Astra.ClaimsGrpHomsCorrespondence2.Four

open Equiv Arche.Lessons.CertFour.PermSmall Shared KleinFour
open Arche.Drills.Items.SubgroupsOfAQuotient (asFinset)

private lemma six : Nat.card (Subgroup (Perm (Fin 3))) = 6 := by
  rw [Nat.card_congr asFinset, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide +kernel

abbrev G := Perm (Fin 4)

private lemma sizes (H : Subgroup G) (h : V ≤ H) :
    H = V ∨ Nat.card H = 8 ∨ H = A 4 ∨ H = ⊤ := by
  have a := Subgroup.card_dvd_of_le h
  have b := H.card_subgroup_dvd_card
  rw [card_V] at a
  rw [card_S4] at b
  have list : Nat.card H = 4 ∨ Nat.card H = 8 ∨ Nat.card H = 12 ∨ Nat.card H = 24 := by
    have le := Nat.le_of_dvd (by decide : 0 < 24) b
    generalize Nat.card H = k at *
    interval_cases k <;> first | decide | contradiction
  rcases list with e | e | e | e
  · exact Or.inl (Subgroup.eq_of_le_of_card_ge h (by rw [e,card_V])).symm
  · exact Or.inr (Or.inl e)
  · refine Or.inr (Or.inr (Or.inl (Perm.eq_alternatingGroup_of_index_eq_two ?_)))
    rw [Subgroup.index_eq_card_div, card_S4, e]
  · exact Or.inr (Or.inr (Or.inr (H.eq_top_of_card_eq (e.trans card_S4.symm))))

theorem s4 :
    (V : Set G) = {1, swap 0 1 * swap 2 3, swap 0 2 * swap 1 3, swap 0 3 * swap 1 2} ∧
    V.Normal ∧ Nonempty ((G ⧸ V) ≃* Perm (Fin 3)) ∧
    (Set.Ici V).ncard = 6 ∧
    Set.Ici V \ {V, A 4, ⊤} = {H : Subgroup G | V ≤ H ∧ Nat.card H = 8} ∧
    {H : Subgroup G | V ≤ H ∧ Nat.card H = 8}.ncard = 3 := by
  obtain ⟨_,_,_,_,⟨iso⟩,_⟩ := S4ModV.byPairings
  have count : (Set.Ici V).ncard = 6 := by
    exact (Nat.card_congr ((QuotientGroup.comapMk'OrderIso V).symm.toEquiv.trans
      iso.mapSubgroup.toEquiv)).trans six
  have topCard : Nat.card (⊤ : Subgroup G) = 24 := Subgroup.card_top.trans card_S4
  have rem : Set.Ici V \ {V, A 4, ⊤} = {H : Subgroup G | V ≤ H ∧ Nat.card H = 8} := by
    ext H
    simp only [Set.mem_sdiff,Set.mem_Ici,Set.mem_insert_iff,Set.mem_singleton_iff,Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h,n⟩
      exact ⟨h,by have := sizes H h; tauto⟩
    · rintro ⟨h,c⟩
      refine ⟨h,?_⟩
      rintro (rfl | rfl | rfl) <;> simp only [card_V,card_A4,topCard] at c <;> contradiction
  refine ⟨rfl,inferInstance,⟨iso⟩,count,rem,?_⟩
  have sub : ({V, A 4, ⊤} : Set (Subgroup G)) ⊆ Set.Ici V := by
    rintro H (rfl | rfl | rfl)
    all_goals apply Set.mem_Ici.mpr
    · exact le_rfl
    · exact V_le
    · exact le_top
  have va : V ≠ A 4 := fun e => by have := card_V; rw [e,card_A4] at this; contradiction
  have vt : V ≠ ⊤ := fun e => by have := card_V; rw [e,topCard] at this; contradiction
  have atp : A 4 ≠ ⊤ := fun e => by have := card_A4; rw [e,topCard] at this; contradiction
  rw [← rem,Set.ncard_sdiff sub,count,Set.ncard_insert_of_notMem (by simp [va,vt]),
    Set.ncard_insert_of_notMem (by simp [atp]),Set.ncard_singleton]

end Arche.Lessons.Astra.ClaimsGrpHomsCorrespondence2.Four
