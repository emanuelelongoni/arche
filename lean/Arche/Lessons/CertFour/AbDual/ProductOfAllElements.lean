import Arche.Lessons.CertFour.AbDual.Shared

namespace Arche.Lessons.CertFour.AbDual.ProductOfAllElements

open scoped Classical in
/-- Source: `grp.abelian.product-of-all-elements.proof-pair-with-inverse`. -/
theorem productOfAllElements (G : Type*) [CommGroup G] [Fintype G] :
    (∏ x : G, x) = ∏ x ∈ Finset.univ.filter (fun x : G => orderOf x = 2), x ∧
      ((∀ x : G, orderOf x ≠ 2) → ∏ x : G, x = 1) ∧
      -- neither product depends on the order of the factors
      (∀ l : List G, l.Nodup → (∀ x, x ∈ l) → l.prod = ∏ x : G, x) ∧
      ∀ l : List G, l.Nodup → (∀ x, x ∈ l ↔ orderOf x = 2) →
        l.prod = ∏ x ∈ Finset.univ.filter (fun x : G => orderOf x = 2), x := by
  -- `T` is the set of elements equal to their own inverse
  let T : Finset G := Finset.univ.filter fun g => g = g⁻¹
  have memT : ∀ g : G, g ∈ T ↔ g = 1 ∨ orderOf g = 2 := by
    intro g
    rw [Finset.mem_filter, eq_inv_iff_mul_eq_one, ← pow_two]
    constructor
    · rintro ⟨-, h⟩
      by_cases h1 : g = 1
      · exact Or.inl h1
      · exact Or.inr (orderOf_eq_prime h h1)
    · rintro (rfl | h)
      · simp
      · exact ⟨Finset.mem_univ _, h ▸ pow_orderOf_eq_one g⟩
  -- outside `T` the pairs `{g, g⁻¹}` cancel
  have outside : ∏ g ∈ Finset.univ.filter (fun g : G => ¬ g = g⁻¹), g = 1 := by
    refine Finset.prod_involution (fun g _ => g⁻¹) (fun g _ => mul_inv_cancel g) ?_ ?_
      (fun g _ => inv_inv g)
    · intro g hg _ h
      exact (Finset.mem_filter.1 hg).2 h.symm
    · intro g hg
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h => (Finset.mem_filter.1 hg).2 ?_⟩
      rw [inv_inv] at h
      exact h.symm
  have hT : ∏ x : G, x = ∏ x ∈ T, x := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun g : G => g = g⁻¹), outside,
      mul_one]
  have hT' : T = insert 1 (Finset.univ.filter fun x : G => orderOf x = 2) := by
    ext g
    rw [memT, Finset.mem_insert, Finset.mem_filter]
    simp
  have main : ∏ x : G, x = ∏ x ∈ Finset.univ.filter (fun x : G => orderOf x = 2), x := by
    rw [hT, hT', Finset.prod_insert (by simp), one_mul]
  refine ⟨main, fun h => ?_, fun l hl hl' => ?_, fun l hl hl' => ?_⟩
  · rw [main, Finset.filter_eq_empty_iff.2 fun x _ => h x, Finset.prod_empty]
  · have : l.toFinset = Finset.univ := by ext; simp [hl']
    rw [← this, List.prod_toFinset _ hl, List.map_id']
  · have : l.toFinset = Finset.univ.filter fun x : G => orderOf x = 2 := by ext; simp [hl']
    rw [← this, List.prod_toFinset _ hl, List.map_id']

end Arche.Lessons.CertFour.AbDual.ProductOfAllElements
