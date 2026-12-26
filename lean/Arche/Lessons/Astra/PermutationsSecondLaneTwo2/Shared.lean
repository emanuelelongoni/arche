import Mathlib.Data.Finset.Card

namespace Arche.Lessons.Astra.PermutationsSecondLaneTwo2.Shared

open Finset

/-- Two chosen members force a common core or a common container.
The member size is written as k+1 so that even singletons are allowed. -/
theorem dichotomy {α I : Type*} [DecidableEq α] {k : ℕ} (M : I → Finset α)
    (i j : I) (ij : i ≠ j) (size : ∀ t, (M t).card = k+1)
    (meet : ∀ t r, t ≠ r → (M t ∩ M r).card = k) :
    (∀ t, M i ∩ M j ⊆ M t) ∨ ∀ t, M t ⊆ M i ∪ M j := by
  have rest {a b : I} {x : α} (ha : x ∈ M a) (hb : x ∉ M b) :
      (M a).erase x ⊆ M b := by
    have hab : a ≠ b := fun e => hb (e ▸ ha)
    have he : M a ∩ M b = (M a).erase x := by
      apply eq_of_subset_of_card_le
      · intro y hy
        obtain ⟨h₁, h₂⟩ := mem_inter.mp hy
        exact mem_erase.mpr ⟨fun e => hb (e ▸ h₂), h₁⟩
      · rw [card_erase_of_mem ha, size, meet a b hab]
        exact le_rfl
    rw [← he]
    exact inter_subset_right
  by_cases hall : ∀ t, M i ∩ M j ⊆ M t
  · exact Or.inl hall
  right
  obtain ⟨c, hc⟩ := not_forall.mp hall
  obtain ⟨x, hx, hxc⟩ := not_subset.mp hc
  obtain ⟨hxi, hxj⟩ := mem_inter.mp hx
  have hC : (M i ∪ M j).erase x = M c := by
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨hne, hy⟩ := mem_erase.mp hy
      rcases mem_union.mp hy with hi | hj
      · exact rest hxi hxc (mem_erase.mpr ⟨hne, hi⟩)
      · exact rest hxj hxc (mem_erase.mpr ⟨hne, hj⟩)
    · rw [card_erase_of_mem (mem_union.mpr (Or.inl hxi)), size]
      have h := card_union_add_card_inter (M i) (M j)
      rw [size, size, meet i j ij] at h
      omega
  intro d
  by_contra hd
  obtain ⟨z, hz, hzQ⟩ := not_subset.mp hd
  have hD : (M d).erase z = M i ∩ M j := by
    apply eq_of_subset_of_card_le
    · exact subset_inter (rest hz (fun h => hzQ (mem_union.mpr (Or.inl h))))
        (rest hz (fun h => hzQ (mem_union.mpr (Or.inr h))))
    · rw [card_erase_of_mem hz, size, meet i j ij]
      exact le_rfl
  have hzc : z ∉ M c := by
    rw [← hC]
    exact fun h => hzQ (mem_erase.mp h).2
  exact hxc (rest hz hzc (hD.symm ▸ hx))

end Arche.Lessons.Astra.PermutationsSecondLaneTwo2.Shared
