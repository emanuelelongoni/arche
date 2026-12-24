import Mathlib

namespace Arche.Lessons.Cosets.Statements.DedekindIntermediate

open scoped Pointwise

/-- Source: grp.cosets.dedekind-intermediate. A factorisation restricts to any
intermediate subgroup, and a trivial intersection stays trivial. -/
theorem dedekindIntermediate {G : Type*} [Group G] (H L : Subgroup G) (K : Set G)
    (hHL : H ≤ L) :
    ((L : Set G) ⊆ (H : Set G) * K → (L : Set G) = (H : Set G) * (K ∩ (L : Set G))) ∧
    ((Set.univ : Set G) = (H : Set G) * K →
      (L : Set G) = (H : Set G) * (K ∩ (L : Set G)) ∧
      ((H : Set G) ∩ K = {1} → (H : Set G) ∩ (K ∩ (L : Set G)) = {1})) := by
  have restrictFactorisation (h : (L : Set G) ⊆ (H : Set G) * K) :
      (L : Set G) = (H : Set G) * (K ∩ (L : Set G)) := by
    ext x
    constructor
    · intro hxL
      obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.mp (h hxL)
      have hbL : b ∈ L := by
        simpa only [inv_mul_cancel_left] using L.mul_mem (L.inv_mem (hHL ha)) hxL
      exact Set.mem_mul.mpr ⟨a, ha, b, ⟨hb, hbL⟩, rfl⟩
    · intro hx
      obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.mp hx
      exact L.mul_mem (hHL ha) hb.2
  refine ⟨restrictFactorisation, ?_⟩
  intro global
  refine ⟨restrictFactorisation (global ▸ Set.subset_univ _), ?_⟩
  intro trivial
  have cut : (H : Set G) ∩ (K ∩ (L : Set G)) = ((H : Set G) ∩ K) ∩ (L : Set G) :=
    (Set.inter_assoc _ _ _).symm
  rw [cut, trivial, Set.inter_eq_left.mpr]
  exact Set.singleton_subset_iff.mpr L.one_mem

end Arche.Lessons.Cosets.Statements.DedekindIntermediate
