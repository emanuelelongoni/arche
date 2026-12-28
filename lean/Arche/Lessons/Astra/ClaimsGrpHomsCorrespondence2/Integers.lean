import Mathlib

namespace Arche.Lessons.Astra.ClaimsGrpHomsCorrespondence2.Integers
noncomputable section
open AddSubgroup
abbrev D := ZMod 10
def five : AddSubgroup D where
  carrier := ↑({0,5} : Finset D)
  zero_mem' := by decide
  add_mem' := by decide
  neg_mem' := by decide

def even : AddSubgroup D where
  carrier := ↑({0,2,4,6,8} : Finset D)
  zero_mem' := by decide
  add_mem' := by decide
  neg_mem' := by decide

#check IsAddCyclic.addSubgroup_eq_iff_card_eq
#check IsAddCyclic.subgroup_eq_iff_card_eq
#check AddSubgroup.card_addSubgroup_dvd_card
#check AddSubgroup.card_subgroup_dvd_card
#check AddSubgroup.eq_bot_iff_card
#check AddSubgroup.card_eq_iff_eq_top
#check Int.quotientZMultiplesNatEquivZMod
#check AddSubgroup.eq_top_of_card_eq
#check Nat.card_eq_two_iff

theorem embed :
    Nonempty ((ℤ ⧸ zmultiples (2:ℤ)) ≃+ ZMod 2) ∧
    ∀ H : AddSubgroup ℤ, ¬ Nonempty (ZMod 2 ≃+ H) := by
  refine ⟨⟨Int.quotientZMultiplesNatEquivZMod 2⟩,?_⟩
  rintro H ⟨e⟩
  have h : e 1 + e 1 = 0 := by rw [← map_add,show (1:ZMod 2)+1=0 by decide,map_zero]
  have a : (e 1).val + (e 1).val = 0 := congrArg Subtype.val h
  have b : e 1 = 0 := Subtype.ext (show (e 1).val = 0 by omega)
  exact one_ne_zero (e.injective (b.trans (map_zero e).symm))
end
end Arche.Lessons.Astra.ClaimsGrpHomsCorrespondence2.Integers
