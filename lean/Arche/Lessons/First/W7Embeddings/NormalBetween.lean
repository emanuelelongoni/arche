import Arche.Lessons.First.W7Embeddings.Normal

/-! The fields between a field and a finite normal extension. -/

namespace Arche.Lessons.First.W7Embeddings.NormalBetween

open Polynomial IntermediateField W7Embeddings.Normal

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- Step 1. The roots of `f` generate `L` over `K`, so they generate it over `M`. -/
theorem step1 {f : K[X]} (hf : IsSplittingField K L f) (M : IntermediateField K L) :
    IsNormal M L := by
  obtain ⟨hs, hgen⟩ := isSplittingField_iff_intermediateField.mp hf
  refine of_splitting (f := f.map (algebraMap K M))
    (isSplittingField_iff_intermediateField.mpr ⟨?_, ?_⟩)
  · rwa [Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
  · rw [rootSet_map]
    have h : adjoin K (f.rootSet L) ≤ (adjoin M (f.rootSet L)).restrictScalars K :=
      adjoin_le_iff.mpr (subset_adjoin M _)
    rw [hgen] at h
    exact top_le_iff.mp fun x _ => h (mem_top (F := K))

/-- Step 2. An embedding `ρ : M → L` over `K` extends to an embedding `L → L`, because `f` splits
over `L` and its roots generate `L`. The extension is an injective linear map of a space of finite
dimension to itself, so it is surjective. -/
theorem step2 {f : K[X]} (hpos : 0 < f.natDegree) (hf : IsSplittingField K L f)
    (M : IntermediateField K L) (ρ : M →ₐ[K] L) :
    ∃ σ : L ≃ₐ[K] L, ∀ x : M, σ x = ρ x := by
  have : FiniteDimensional K L := IsSplittingField.finiteDimensional L f
  obtain ⟨hs, hgen⟩ := isSplittingField_iff_intermediateField.mp hf
  have hf0 : f.map (algebraMap K L) ≠ 0 := Polynomial.map_ne_zero (ne_zero_of_natDegree_gt hpos)
  obtain ⟨σ, hσ⟩ := exists_algHom_of_adjoin_splits (S := f.rootSet L) (K := L)
    (fun b hb => ⟨Algebra.IsIntegral.isIntegral b,
      hs.of_dvd hf0 (Polynomial.map_dvd _ (minpoly.dvd K b (mem_rootSet.mp hb).2))⟩) ρ hgen
  have hinj : Function.Injective σ.toLinearMap := σ.toRingHom.injective
  have hsurj : Function.Surjective σ.toLinearMap := LinearMap.injective_iff_surjective.mp hinj
  exact ⟨AlgEquiv.ofBijective σ ⟨hinj, hsurj⟩, fun x => DFunLike.congr_fun hσ x⟩

/-- Step 3. The restriction of `σ` and the inclusion are two embeddings of `M` that agree on `K`,
so by part (c) of `fld.embeddings.normal` they have the same image. -/
theorem step3 [FiniteDimensional K L] (M : IntermediateField K L) (hM : IsNormal K M)
    (σ : L ≃ₐ[K] L) : M.map σ.toAlgHom = M := by
  have him := normal.2 hM L (σ.toAlgHom.comp M.val).toRingHom M.val.toRingHom
    fun x => σ.commutes x
  ext x
  have hx := SetLike.ext_iff.mp him x
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨z, hz⟩ := hx.mp ⟨⟨y, hy⟩, rfl⟩
    exact hz ▸ z.2
  · intro h
    obtain ⟨z, hz⟩ := hx.mpr ⟨⟨x, h⟩, rfl⟩
    exact ⟨z, z.2, hz⟩

/-- Step 4. If all automorphisms preserve `M`, a root `a ∈ M` of an irreducible polynomial goes to
any other root `b ∈ L` by an automorphism, so `b ∈ M`. -/
theorem step4 [FiniteDimensional K L] (hL : IsNormal K L) (M : IntermediateField K L)
    (hM : ∀ σ : L ≃ₐ[K] L, M.map σ.toAlgHom = M) : IsNormal K M := by
  refine ⟨inferInstance, fun g hg ⟨a, ha⟩ => ?_⟩
  have haL : aeval (a : L) g = 0 := by
    have := congrArg M.val ha
    rwa [← aeval_algHom_apply, map_zero] at this
  refine splits_of_splits (hL.2 g hg ⟨a, haL⟩) fun b hb => ?_
  obtain ⟨ρ, hρ⟩ := send (Algebra.IsIntegral.isIntegral (a : L))
    (root_minpoly hg haL (mem_rootSet.mp hb).2)
  obtain ⟨f, hpos, hf⟩ := Normal.step1 hL
  obtain ⟨σ, hσ⟩ := step2 hpos hf _ ρ
  rw [← hM σ]
  exact ⟨a, a.2, (hσ (AdjoinSimple.gen K (a : L))).trans hρ⟩

/-- `fld.embeddings.normal-between.proof`: (a) `L/M` is normal; (b) every embedding `M → L` over `K`
is the restriction of an automorphism; (c) `M/K` is normal exactly if `σ(M) = M` for all `σ`. -/
theorem normal_between [FiniteDimensional K L] (hL : IsNormal K L) (M : IntermediateField K L) :
    IsNormal M L ∧
    (∀ ρ : M →ₐ[K] L, ∃ σ : L ≃ₐ[K] L, ∀ x : M, σ x = ρ x) ∧
    (IsNormal K M ↔ ∀ σ : L ≃ₐ[K] L, M.map σ.toAlgHom = M) := by
  obtain ⟨f, hpos, hf⟩ := Normal.step1 hL
  exact ⟨step1 hf M, step2 hpos hf M, step3 M, step4 hL M⟩

end Arche.Lessons.First.W7Embeddings.NormalBetween
