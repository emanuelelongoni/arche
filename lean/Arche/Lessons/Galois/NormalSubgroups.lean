/-
Copyright (c) 2020 Thomas Browning, Patrick Lutz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Browning, Patrick Lutz, Yongle Hu, Jingting Wang
-/
import Mathlib
namespace Arche.Lessons.Galois.NormalSubgroups
open IntermediateField Module
open scoped Pointwise
variable {K L : Type*} [Field K] [Field L] [Algebra K L] (M : IntermediateField K L)

-- Conjugation calculation adapted from Mathlib.FieldTheory.Galois.Basic.
/-- fld.galois.normal-subgroups.proof (a). -/
theorem conjugate (σ : (L ≃ₐ[K] L)) :
    (M.map σ.toAlgHom).fixingSubgroup = (MulAut.conj σ) • M.fixingSubgroup := by
  ext τ
  simp only [coe_map, AlgEquiv.coe_toAlgHom, Set.mem_image, SetLike.mem_coe, AlgEquiv.smul_def,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← AlgEquiv.symm_apply_eq,
    IntermediateField.fixingSubgroup, _root_.mem_fixingSubgroup_iff]
  rfl

variable [FiniteDimensional K L] [IsGalois K L]
/-- fld.galois.normal-subgroups.proof (b), including the action on each element. -/
theorem normalCriterion : (IsGalois K M ↔ M.fixingSubgroup.Normal) ∧
    ∀ [M.fixingSubgroup.Normal], ∃ e : ((L ≃ₐ[K] L) ⧸ M.fixingSubgroup) ≃* (M ≃ₐ[K] M),
      ∀ σ : L ≃ₐ[K] L, ∀ x : M, (e σ x : L) = σ x := by
  have forward (hn : M.fixingSubgroup.Normal) :
      IsGalois K M ∧ ∃ e : ((L ≃ₐ[K] L) ⧸ M.fixingSubgroup) ≃* (M ≃ₐ[K] M),
        ∀ σ : L ≃ₐ[K] L, ∀ x : M, (e σ x : L) = σ x := by
    have stable (σ : L ≃ₐ[K] L) : M.map σ.toAlgHom = M := by
      rw [← IsGalois.fixedField_fixingSubgroup (M.map σ.toAlgHom), conjugate,
        Subgroup.Normal.conj_smul_eq_self, IsGalois.fixedField_fixingSubgroup]
    have : Normal K M := normal_iff_forall_map_eq'.mpr stable
    let r : (L ≃ₐ[K] L) →* (M ≃ₐ[K] M) := AlgEquiv.restrictNormalHom M
    have ker : r.ker = M.fixingSubgroup := M.restrictNormalHom_ker
    have size : Nat.card r.range = finrank K M := by
      rw [← Subgroup.index_ker, ker, M.finrank_eq_fixingSubgroup_index]
    have bound : Nat.card (M ≃ₐ[K] M) ≤ finrank K M := by
      rw [Nat.card_eq_fintype_card]
      exact AlgEquiv.card_le
    have eq := bound.antisymm (size.ge.trans (Nat.card_le_card_of_injective (fun x : r.range => x.val) Subtype.val_injective))
    have onto : Function.Surjective r :=
      MonoidHom.range_eq_top.mp (r.range.eq_top_of_card_eq (size.trans eq.symm))
    exact ⟨IsGalois.of_card_aut_eq_finrank K M eq, QuotientGroup.liftEquiv _ onto ker.symm,
      fun σ x => AlgEquiv.restrictNormal_commutes σ M x⟩
  have reverseImp (h : IsGalois K M) : M.fixingSubgroup.Normal := by
    apply Subgroup.Normal.of_conjugate_fixed
    intro σ
    have inc : M.map σ.toAlgHom ≤ M := by
      rintro _ ⟨x,hx,rfl⟩
      let a : M := ⟨x,hx⟩
      have root : σ x ∈ (minpoly K a).rootSet L := by
        rw [IntermediateField.minpoly_eq, Polynomial.mem_rootSet]
        exact ⟨minpoly.ne_zero (IsIntegral.of_finite K x), minpoly.aeval_algHom K σ.toAlgHom x⟩
      rw [← (IsGalois.splits K a).image_rootSet M.val] at root
      obtain ⟨y,_,hy⟩ := root
      exact hy ▸ y.property
    have same := eq_of_le_of_finrank_eq inc (M.equivMap σ.toAlgHom).toLinearEquiv.finrank_eq.symm
    rw [← conjugate, same]
  exact ⟨⟨reverseImp, fun hn => (forward hn).1⟩, (forward inferInstance).2⟩
end Arche.Lessons.Galois.NormalSubgroups
