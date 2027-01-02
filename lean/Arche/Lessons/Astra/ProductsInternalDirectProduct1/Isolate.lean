import Mathlib

namespace Arche.Lessons.Astra.ProductsInternalDirectProduct1.Isolate

theorem nontrivial_product {G ι : Type*} [Group G] (H : ι → Subgroup G)
    (indep : ∀ i, H i ⊓ (⨆ j, ⨆ (_ : j ≠ i), H j) = ⊥)
    (pieces : List (Σ i, H i)) (hne : pieces ≠ [])
    (distinct : (pieces.map Sigma.fst).Nodup)
    (nz : ∀ p ∈ pieces, (p.2 : G) ≠ 1) :
    (pieces.map fun p => (p.2 : G)).prod ≠ 1 := by
  cases pieces with
  | nil => exact (hne rfl).elim
  | cons p l =>
    let J := ⨆ j, ⨆ (_ : j ≠ p.1), H j
    have rest : (l.map fun q => (q.2 : G)).prod ∈ J := by
      apply J.list_prod_mem
      intro x hx
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx
      have ne : q.1 ≠ p.1 := fun e =>
        (List.nodup_cons.mp distinct).1 (List.mem_map.mpr ⟨q,hq,e⟩)
      have incl : H q.1 ≤ J := le_iSup_of_le q.1 (le_iSup_of_le ne le_rfl)
      exact incl q.2.property
    intro e
    rw [List.map_cons, List.prod_cons] at e
    have a : (p.2 : G) ∈ H p.1 ⊓ J :=
      ⟨p.2.property, (eq_inv_of_mul_eq_one_left e).symm ▸ J.inv_mem rest⟩
    rw [show H p.1 ⊓ J = ⊥ from indep _, Subgroup.mem_bot] at a
    exact nz p List.mem_cons_self a

end Arche.Lessons.Astra.ProductsInternalDirectProduct1.Isolate
