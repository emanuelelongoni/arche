import Mathlib
import Arche.Lessons.GroupProofs.FreePresentations2.Shared

namespace Arche.Lessons.Astra.FreePresentations1.FreeQuotient

open Arche.Lessons.GroupProofs.FreePresentations2.Shared
open Subgroup
variable {X G : Type*} [Group G]

private lemma universal {φ : X → G} (h : closure (Set.range φ) = ⊤) :
    (∀ i, FreeGroup.lift φ (FreeGroup.of i) = φ i) ∧
    Function.Surjective (FreeGroup.lift φ) ∧ Nonempty (G ≃* (FreeGroup X ⧸ (FreeGroup.lift φ).ker)) := by
  have sur := FreeGroup.lift_surjective_iff_closure_range_eq_top.mpr h
  exact ⟨fun _ => FreeGroup.lift_apply_of, sur, ⟨(QuotientGroup.quotientKerEquivOfSurjective _ sur).symm⟩⟩

theorem certificate (G : Type*) [Group G] :
    (∀ S : Set G, closure S = ⊤ →
      let π := FreeGroup.lift ((↑) : S → G)
      (∀ s : S, π (FreeGroup.of s) = s) ∧ Function.Surjective π ∧
      Nonempty (G ≃* (FreeGroup S ⧸ π.ker)) ∧
      ∃ R : Set (Word S), (∀ r ∈ R, FreeGroup.IsReduced r) ∧ FreeGroup.mk '' R = π.ker ∧
        normalClosure (FreeGroup.mk '' R) = π.ker ∧ Nonempty (G ≃* Pres R)) ∧
    (∃ K : Subgroup (FreeGroup G), ∃ _ : K.Normal, Nonempty (G ≃* (FreeGroup G ⧸ K))) ∧
    (∀ n : ℕ, ∀ g : Fin n → G, closure (Set.range g) = ⊤ →
      (∀ i, FreeGroup.lift g (FreeGroup.of i) = g i) ∧ Function.Surjective (FreeGroup.lift g) ∧
      Nonempty (G ≃* (FreeGroup (Fin n) ⧸ (FreeGroup.lift g).ker))) := by
  classical
  refine ⟨fun S h => ?_, ?_, fun _ _ => universal⟩
  · let π := FreeGroup.lift ((↑) : S → G)
    obtain ⟨gen,sur,iso⟩ := universal (φ := ((↑) : S → G)) (by rwa [Subtype.range_coe])
    let R := FreeGroup.toWord '' (π.ker : Set (FreeGroup S))
    have eq : FreeGroup.mk '' R = π.ker := by
      unfold R
      rw [Set.image_image]
      simp [FreeGroup.mk_toWord]
    have norm : normalClosure (FreeGroup.mk '' R) = π.ker := by
      rw [eq]
      exact le_antisymm (normalClosure_le_normal (Set.Subset.refl _)) subset_normalClosure
    refine ⟨gen,sur,iso,R,?_,eq,norm,?_⟩
    · rintro _ ⟨x,_,rfl⟩
      exact FreeGroup.isReduced_toWord
    · change Nonempty (G ≃* (FreeGroup S ⧸ normalClosure (FreeGroup.mk '' R)))
      exact ⟨iso.some.trans (QuotientGroup.quotientMulEquivOfEq norm.symm)⟩
  · obtain ⟨_,_,iso⟩ := universal (φ := (id : G → G)) (by simp)
    exact ⟨_,inferInstance,iso⟩

end Arche.Lessons.Astra.FreePresentations1.FreeQuotient
