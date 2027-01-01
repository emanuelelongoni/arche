import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace Arche.Lessons.Astra.ClaimsDevLinDimensionMeetingForcedToShare1.Pair

open Module Submodule

/-- Take the first u and the last w vectors of an independent family of
length u + w - d. The two blocks together span the entire family. -/
theorem certificate (K : Type*) [Field K] (n u w d : ℕ) :
    ((∃ U W : Submodule K (Fin n → K), finrank K U = u ∧ finrank K W = w ∧
      finrank K (U ⊓ W : Submodule K (Fin n → K)) = d) ↔
      d ≤ u ∧ d ≤ w ∧ u + w ≤ n + d) ∧
    (∀ U W : Submodule K (Fin n → K), finrank K U = u → finrank K W = w →
      finrank K (U ⊓ W : Submodule K (Fin n → K)) = d →
      finrank K (U ⊔ W : Submodule K (Fin n → K)) = u + w - d) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨U, W, rfl, rfl, rfl⟩
    refine ⟨Submodule.finrank_mono inf_le_left, Submodule.finrank_mono inf_le_right, ?_⟩
    rw [← finrank_sup_add_finrank_inf_eq]
    exact Nat.add_le_add_right (by simpa using finrank_le (U ⊔ W)) _
  · rintro ⟨hdu, hdw, h⟩
    have ht : u + w - d ≤ finrank K (Fin n → K) := by simp; omega
    obtain ⟨b, hb⟩ := exists_linearIndependent_of_le_finrank ht
    let g : Fin u → Fin (u+w-d) := fun i => ⟨i, by omega⟩
    let j : Fin w → Fin (u+w-d) := fun i => ⟨u - d + i, by omega⟩
    have hg : Function.Injective g := fun i k e => Fin.ext (congrArg (@Fin.val (u+w-d)) e)
    have hj : Function.Injective j := fun i k e => Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))
    have hu : finrank K (span K (Set.range (b ∘ g))) = u := by
      simpa using finrank_span_eq_card (hb.comp g hg)
    have hw : finrank K (span K (Set.range (b ∘ j))) = w := by
      simpa using finrank_span_eq_card (hb.comp j hj)
    refine ⟨_, _, hu, hw, ?_⟩
    have cover : Set.range (b ∘ g) ∪ Set.range (b ∘ j) = Set.range b := by
      apply Set.Subset.antisymm
      · exact Set.union_subset (Set.range_comp_subset_range _ _) (Set.range_comp_subset_range _ _)
      rintro _ ⟨i, rfl⟩
      by_cases hi : i.val < u
      · exact Or.inl ⟨⟨i, hi⟩, rfl⟩
      · refine Or.inr ⟨⟨i.val - (u-d), by omega⟩, ?_⟩
        apply congrArg b
        apply Fin.ext
        simp only [j]
        omega
    have hs := finrank_sup_add_finrank_inf_eq (span K (Set.range (b ∘ g)))
      (span K (Set.range (b ∘ j)))
    rw [hu, hw, ← span_union, cover, finrank_span_eq_card hb, Fintype.card_fin] at hs
    omega
  · intro U W hu hw hd
    have := finrank_sup_add_finrank_inf_eq U W
    omega

end Arche.Lessons.Astra.ClaimsDevLinDimensionMeetingForcedToShare1.Pair
