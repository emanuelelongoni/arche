import Mathlib

namespace Arche.Lessons.Abelian.ProductOfAllElements

open scoped Classical

/-- Source: `grp.abelian.product-of-all-elements` and
`grp.abelian.product-of-all-elements.proof-pair-with-inverse`. The product in a
finite abelian group is the product over its elements of order two, and is one
if there are none. -/
theorem productOfAllElements (G : Type*) [CommGroup G] [Fintype G] :
    (∏ x : G, x) = (∏ x ∈ Finset.univ with orderOf x = 2, x) ∧
      ((¬ ∃ x : G, orderOf x = 2) → (∏ x : G, x) = 1) := by
  have hcancel : (∏ x ∈ Finset.univ with ¬ orderOf x = 2, x) = (1 : G) := by
    -- Mathlib's involution lemma performs the pairing without constructing the
    -- pairs explicitly. The identity can stay in this factor as a fixed point
    -- because its contribution is one.
    apply Finset.prod_involution (fun (x : G) _ => x⁻¹)
    · intro x _
      exact mul_inv_cancel x
    · intro x hx hne hfixed
      have hsq : x ^ 2 = 1 := by
        rw [pow_two, mul_eq_one_iff_eq_inv, hfixed]
      exact (Finset.mem_filter.mp hx).2 (orderOf_eq_prime hsq hne)
    · intro x hx
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and, orderOf_inv] using hx
    · intro x _
      exact inv_inv x
  have hprod : (∏ x : G, x) = ∏ x ∈ Finset.univ with orderOf x = 2, x := by
    have hsplit := Finset.prod_filter_mul_prod_filter_not
      (Finset.univ : Finset G) (fun x => orderOf x = 2) (fun x => x)
    rw [hcancel, mul_one] at hsplit
    exact hsplit.symm
  refine ⟨hprod, fun hnone => ?_⟩
  have hempty : Finset.univ.filter (fun x : G => orderOf x = 2) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact hnone ⟨x, (Finset.mem_filter.mp hx).2⟩
  rw [hprod, hempty, Finset.prod_empty]

end Arche.Lessons.Abelian.ProductOfAllElements
