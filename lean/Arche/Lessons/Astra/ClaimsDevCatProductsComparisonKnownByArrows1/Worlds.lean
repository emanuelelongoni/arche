import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevCatProductsComparisonKnownByArrows1.Worlds
theorem certificate :
    (∀ x y p : ℕ, 0 < x → 0 < y → 0 < p →
      ((p ∣ x ∧ p ∣ y ∧ ∀ s : ℕ, 0 < s → s ∣ x → s ∣ y → s ∣ p) ↔ p = Nat.gcd x y)) ∧
    (∀ x y p : ℝ, (p ≤ x ∧ p ≤ y ∧ ∀ s : ℝ, s ≤ x → s ≤ y → s ≤ p) ↔ p = min x y) ∧
    (∀ (α : Type*) (A B P : Set α),
      (P ⊆ A ∧ P ⊆ B ∧ ∀ S : Set α, S ⊆ A → S ⊆ B → S ⊆ P) ↔ P = A ∩ B) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y p hx _ _
    constructor
    · rintro ⟨a,b,c⟩
      exact Nat.dvd_antisymm (Nat.dvd_gcd a b)
        (c _ (Nat.gcd_pos_of_pos_left _ hx) (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..))
    · rintro rfl
      exact ⟨Nat.gcd_dvd_left .., Nat.gcd_dvd_right .., fun _ _ => Nat.dvd_gcd⟩
  · intro x y p
    constructor
    · rintro ⟨a,b,c⟩
      exact le_antisymm (le_min a b) (c _ (min_le_left ..) (min_le_right ..))
    · rintro rfl
      exact ⟨min_le_left .., min_le_right .., fun _ => le_min⟩
  · intro α A B P
    constructor
    · rintro ⟨a,b,c⟩
      exact Set.Subset.antisymm (Set.subset_inter a b)
        (c _ Set.inter_subset_left Set.inter_subset_right)
    · rintro rfl
      exact ⟨Set.inter_subset_left, Set.inter_subset_right, fun _ => Set.subset_inter⟩
end Arche.Lessons.Astra.ClaimsDevCatProductsComparisonKnownByArrows1.Worlds
