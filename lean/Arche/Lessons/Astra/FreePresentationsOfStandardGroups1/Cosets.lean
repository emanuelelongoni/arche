import Mathlib

namespace Arche.Lessons.Astra.FreePresentationsOfStandardGroups1.Cosets

open MulOpposite Pointwise

variable {G : Type*} [Group G]

/-- Encode the right coset Hg by the inverse coset g⁻¹H. -/
def right (H : Subgroup G) (g : G) : G ⧸ H := QuotientGroup.mk g⁻¹

theorem certificate (S : Set G) (gen : Subgroup.closure S = ⊤)
    (H : Subgroup G) {k : ℕ} (rep : Fin k → G)
    (first : ∃ i, right H (rep i) = right H 1)
    (step : ∀ i, ∀ s ∈ S, ∃ j, right H (rep j) = right H (rep i * s)) :
    (∀ g, ∃ i, right H (rep i) = right H g) ∧ H.index ≤ k ∧
    (Finite H → Finite G ∧ Nat.card G ≤ k * Nat.card H) := by
  let f := fun i => right H (rep i)
  let L := Set.range f
  have fin : L.Finite := Set.finite_range f
  have move (g s : G) : s⁻¹ • right H g = right H (g*s) := by
    rw [right,right,mul_inv_rev]
    rfl
  have all (g : G) : Set.MapsTo (fun x => g⁻¹ • x) L L := by
    have hg : g ∈ Subgroup.closure S := gen ▸ Subgroup.mem_top g
    induction hg using Subgroup.closure_induction with
    | mem s hs =>
      rintro _ ⟨i,rfl⟩
      change s⁻¹ • right H (rep i) ∈ L
      rw [move]
      exact step i s hs
    | one => intro x hx; simpa
    | mul x y _ _ hx hy =>
      intro a ha
      simpa only [mul_inv_rev,mul_smul] using hy (hx ha)
    | inv x _ hx =>
      have onto := (fin.injOn_iff_bijOn_of_mapsTo hx).mp (MulAction.injective x⁻¹).injOn
      intro a ha
      obtain ⟨b,hb,rfl⟩ := onto.surjOn ha
      simpa using hb
  have cover (g : G) : right H g ∈ L := by
    simpa only [move,one_mul] using all g (show right H 1 ∈ L from first)
  have sur : Function.Surjective f := by
    intro x
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective x
    simpa [right,L,Set.mem_range] using cover g⁻¹
  have := Finite.of_surjective f sur
  have bound : H.index ≤ k := by
    rw [Subgroup.index_eq_card]
    simpa using Nat.card_le_card_of_surjective f sur
  refine ⟨cover,bound,fun h => ⟨Nat.finite_of_card_ne_zero ?_,?_⟩⟩
  · rw [← H.index_mul_card]
    exact mul_ne_zero H.index_ne_zero_of_finite Nat.card_pos.ne'
  · rw [← H.index_mul_card]
    exact Nat.mul_le_mul_right _ bound

end Arche.Lessons.Astra.FreePresentationsOfStandardGroups1.Cosets
