import Mathlib.Order.Closure

namespace Arche.Lessons.Astra.ClaimsDevGrpOrderClosureOperatorRubberBand1.Union

theorem certificate {X : Type*} (c : ClosureOperator (Set X)) :
    (∀ A B : Set X, c (A ∪ B) = c A ∪ c B) ↔
    (∀ A B : Set X, c A = A → c B = B → c (A ∪ B) = A ∪ B) := by
  constructor
  · intro h A B ha hb
    rw [h, ha, hb]
  · intro h A B
    apply Set.Subset.antisymm
    · have incl : A ∪ B ⊆ c A ∪ c B := Set.union_subset_union (c.le_closure A) (c.le_closure B)
      exact (c.monotone incl).trans_eq (h _ _ (c.idempotent A) (c.idempotent B))
    · exact Set.union_subset (c.monotone Set.subset_union_left) (c.monotone Set.subset_union_right)

end Arche.Lessons.Astra.ClaimsDevGrpOrderClosureOperatorRubberBand1.Union
