import Arche.Drills.Items.WhatANumberForbids
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.GroupTheory.IndexNormal

namespace Arche.Lessons.Astra.LevelsAboveTreatises.GroupsApart
open Equiv Equiv.Perm alternatingGroup

/-- Successive normal inclusions, with indices the orders of the factors. -/
theorem series :
    (alternatingGroup (Fin 4)).Normal ∧ (alternatingGroup (Fin 4)).index = 2 ∧
    (kleinFour (Fin 4)).Normal ∧ (kleinFour (Fin 4)).index = 3 ∧
    ∃ H : Subgroup (kleinFour (Fin 4)), H.Normal ∧ H.index = 2 ∧
      (⊥ : Subgroup H).index = 2 := by
  have ha : Nat.card (alternatingGroup (Fin 4)) = 12 := by
    rw [nat_card_alternatingGroup, Nat.card_fin]; decide
  have hs : Nat.card (Perm (Fin 4)) = 24 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; decide
  have hv := kleinFour_card_of_card_eq_four (Nat.card_fin 4)
  refine ⟨inferInstance, ?_, normal_kleinFour (Nat.card_fin 4), ?_, ?_⟩
  · have h := (alternatingGroup (Fin 4)).index_mul_card
    rw [ha, hs] at h
    omega
  · have h := (kleinFour (Fin 4)).index_mul_card
    rw [hv, ha] at h
    omega
  · obtain ⟨H, hH⟩ := Sylow.exists_subgroup_card_pow_prime (G := kleinFour (Fin 4))
      2 (n := 1) (by rw [hv]; decide)
    change Nat.card H = 2 at hH
    have hi := H.index_mul_card
    rw [hH, hv] at hi
    have he : H.index = 2 := by omega
    exact ⟨H, Subgroup.normal_of_index_eq_two he, he, by rw [Subgroup.index_bot, hH]⟩

theorem five : IsSimpleGroup (alternatingGroup (Fin 5)) ∧
    Nat.card (alternatingGroup (Fin 5)) = 60 := by
  refine ⟨alternatingGroup.isSimpleGroup (by simp), ?_⟩
  rw [nat_card_alternatingGroup, Nat.card_fin]; decide

theorem minimum (G : Type*) [Group G] [Finite G] [IsSimpleGroup G]
    (h : ¬(Nat.card G).Prime) : 60 ≤ Nat.card G := by
  apply Arche.Drills.Items.WhatANumberForbids.at_least_sixty
  intro hc
  letI : IsMulCommutative G := ⟨⟨hc⟩⟩
  exact h (Group.is_simple_iff_prime_card.mp inferInstance)

end Arche.Lessons.Astra.LevelsAboveTreatises.GroupsApart
