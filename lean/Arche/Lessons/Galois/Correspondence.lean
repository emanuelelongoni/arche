import Mathlib
namespace Arche.Lessons.Galois.Correspondence
open Module IntermediateField
variable {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
  [IsGalois K L]

/-- fld.galois.correspondence.proof -/
theorem correspondence :
    Function.LeftInverse fixingSubgroup (@fixedField K _ L _ _) ∧
    Function.LeftInverse fixedField (@fixingSubgroup K _ L _ _) ∧
    Antitone (@fixedField K _ L _ _) ∧ Antitone (@fixingSubgroup K _ L _ _) ∧
    ∀ H : Subgroup (L ≃ₐ[K] L), IsGalois (fixedField H) L ∧
      finrank (fixedField H) L = Nat.card H ∧ finrank K (fixedField H) = H.index := by
  have artin (H : Subgroup (L ≃ₐ[K] L)) :
      fixingSubgroup (fixedField H) = H ∧ finrank (fixedField H) L = Nat.card H :=
    ⟨fixingSubgroup_fixedField H, finrank_fixedField_eq_card H⟩
  have galoisOver (M : IntermediateField K L) : IsGalois M L := by
    obtain ⟨p,hp,sp⟩ := IsGalois.is_separable_splitting_field K L
    exact IsGalois.of_separable_splitting_field (E := L) (p := p.map (algebraMap K M)) hp.map
  have back (M : IntermediateField K L) : fixedField M.fixingSubgroup = M := by
    have := galoisOver M
    have inc : M ≤ fixedField M.fixingSubgroup :=
      (le_fixedField_iff_le_fixingSubgroup _ _).mpr le_rfl
    apply (eq_of_le_of_finrank_eq' inc _).symm
    rw [(artin _).2, Nat.card_congr (fixingSubgroupEquiv M).toEquiv,
      IsGalois.card_aut_eq_finrank]
  refine ⟨fun H => (artin H).1, back, ?_, ?_, fun H => ⟨galoisOver _, (artin H).2, ?_⟩⟩
  · intro H J h x hx
    exact (mem_fixedField_iff H x).mpr fun σ hs => (mem_fixedField_iff J x).mp hx σ (h hs)
  · intro M N h σ hs
    exact (mem_fixingSubgroup_iff M σ).mpr fun x hx =>
      (mem_fixingSubgroup_iff N σ).mp hs x (h hx)
  · apply Nat.eq_of_mul_eq_mul_right (show 0 < Nat.card H from Nat.card_pos)
    rw [Subgroup.index_mul_card, ← (artin H).2, finrank_mul_finrank,
      IsGalois.card_aut_eq_finrank]
end Arche.Lessons.Galois.Correspondence
