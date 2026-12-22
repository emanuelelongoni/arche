import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.IntervalCases

namespace Arche.Developments.CosetsQuotientGroupCosetsFormAGroup.Check06

abbrev R := ZMod 12
def N : AddSubgroup R where
  carrier := {x | x = 0 ∨ x = 6}
  zero_mem' := Or.inl rfl
  add_mem' := by decide
  neg_mem' := by decide

abbrev q := QuotientAddGroup.mk' N

theorem certificate :
    Nat.card (R ⧸ N) = 6 ∧
    addOrderOf (1 : R) = 12 ∧ addOrderOf (q 1) = 6 ∧
    addOrderOf (2 : R) = 6 ∧ addOrderOf (q 2) = 3 ∧
    addOrderOf (3 : R) = 4 ∧ addOrderOf (q 3) = 2 ∧
    addOrderOf (4 : R) = 3 ∧ addOrderOf (q 4) = 3 ∧
    addOrderOf (6 : R) = 2 ∧ addOrderOf (q 6) = 1 := by
  have eq (x : R) : q x = 0 ↔ x = 0 ∨ x = 6 :=
    QuotientAddGroup.eq_zero_iff x
  constructor
  · have eq' (x y : R) : q x = q y ↔ -x + y = 0 ∨ -x + y = 6 :=
      QuotientAddGroup.eq
    have bij : Function.Bijective (fun i : Fin 6 => q (i.val : R)) := by
      constructor
      · unfold Function.Injective
        simp only [eq']
        decide
      · intro y
        obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective N y
        revert x
        simp only [eq']
        decide
    rw [← Nat.card_congr (Equiv.ofBijective _ bij), Nat.card_fin]
  repeat' apply And.intro
  all_goals
    apply (addOrderOf_eq_iff (by decide)).mpr
    constructor
    · try simp only [← map_nsmul, eq]
      decide
    · intro m hm hp
      interval_cases m <;> simp only [ne_eq, ← map_nsmul, eq] <;> decide

#print axioms certificate
end Arche.Developments.CosetsQuotientGroupCosetsFormAGroup.Check06
