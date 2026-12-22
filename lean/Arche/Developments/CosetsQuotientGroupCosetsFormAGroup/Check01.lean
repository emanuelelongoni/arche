import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.GroupTheory.OrderOfElement

namespace Arche.Developments.CosetsQuotientGroupCosetsFormAGroup.Check01

abbrev R := ZMod 12
def N : AddSubgroup R where
  carrier := {x | x = 0 ∨ x = 6}
  zero_mem' := Or.inl rfl
  add_mem' := by decide
  neg_mem' := by decide

abbrev q := QuotientAddGroup.mk' N

theorem certificate :
    Function.Bijective (fun i : Fin 6 => q (i.val : R)) ∧
    q 4 + q 4 = q 2 ∧ q 7 + q 8 = q 3 ∧ -q 2 = q 4 ∧
    5 • q 5 = q 1 ∧ q 1 + q 11 = q 0 := by
  have eq (x y : R) : q x = q y ↔ -x + y = 0 ∨ -x + y = 6 :=
    QuotientAddGroup.eq
  constructor
  · constructor
    · unfold Function.Injective
      simp only [eq]
      decide
    · intro y
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective N y
      revert x
      simp only [eq]
      decide
  · rw [← map_add, ← map_add, ← map_neg, ← map_nsmul, ← map_add]
    simp only [eq]
    decide

#print axioms certificate
end Arche.Developments.CosetsQuotientGroupCosetsFormAGroup.Check01
