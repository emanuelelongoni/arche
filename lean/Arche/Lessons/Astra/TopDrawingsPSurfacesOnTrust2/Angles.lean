import Mathlib
namespace Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.Angles
open MeasureTheory Set Real Filter Topology
noncomputable section

theorem finite_fibres (K : Set ℝ) (hk : IsCompact K) (f : ℝ → ℝ)
    (hf : ∀ x ∈ K, DifferentiableAt ℝ f x) :
    ∀ᵐ a : ℝ, (K ∩ f ⁻¹' {a}).Finite := by
  let C := K ∩ {x | deriv f x = 0}
  have null : volume (f '' C) = 0 := by
    apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume (f' := fun _ => (0 : ℝ →L[ℝ] ℝ))
    · intro x hx
      have h := (hf x hx.1).hasDerivAt
      rw [show deriv f x = 0 from hx.2] at h
      simpa using h.hasFDerivAt.hasFDerivWithinAt (s := C)
    · simp
  have avoid : ∀ᵐ a : ℝ, a ∉ f '' C := by simpa only [ae_iff,not_not,ofPred_mem_eq]
  filter_upwards [avoid] with a ha
  have hc : ContinuousOn f K := fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have compact := hk.of_isClosed_subset (hc.preimage_isClosed_of_isClosed hk.isClosed
    (isClosed_singleton (x := a))) inter_subset_left
  by_contra hi
  obtain ⟨x,hx,h⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hi compact Subset.rfl
  have d : HasDerivWithinAt f 0 (K ∩ f ⁻¹' {a}) x :=
    (hasDerivWithinAt_const _ _ a).congr (fun _ ht => ht.2) hx.2
  have e := (hf x hx.1).hasDerivAt.hasDerivWithinAt.derivWithin h.uniqueDiffWithinAt
  exact ha ⟨x,⟨hx.1,e.symm.trans (d.derivWithin h.uniqueDiffWithinAt)⟩,hx.2⟩

theorem directions {ι : Type} [Finite ι] (θ : ι → ℝ → ℝ)
    (h : ∀ i, ∀ x ∈ Icc (0:ℝ) 1, DifferentiableAt ℝ (θ i) x) :
    ∀ᵐ α : ℝ, ∀ i, {x ∈ Icc (0:ℝ) 1 | ∃ k : ℤ, θ i x = α + k * π}.Finite := by
  have reg : ∀ᵐ α : ℝ, ∀ i, ∀ k : ℤ,
      (Icc (0:ℝ) 1 ∩ (fun x => θ i x - k * π) ⁻¹' {α}).Finite :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun k =>
      finite_fibres _ isCompact_Icc _ (fun x hx => (h i x hx).sub_const _)
  filter_upwards [reg] with α ha
  intro i
  have hc : ContinuousOn (fun x => (θ i x - α) / π) (Icc (0:ℝ) 1) :=
    fun x hx => (((h i x hx).sub_const α).div_const π).continuousAt.continuousWithinAt
  have hc' := isCompact_Icc.image_of_continuousOn hc
  obtain ⟨a,ha'⟩ := hc'.bddBelow
  obtain ⟨b,hb'⟩ := hc'.bddAbove
  apply ((finite_Icc (⌊a⌋ : ℤ) ⌈b⌉).biUnion (fun k _ => ha i k)).subset
  rintro x ⟨hx,k,hk⟩
  have mem : (θ i x - α) / π ∈ Icc a b :=
    ⟨ha' (mem_image_of_mem _ hx),hb' (mem_image_of_mem _ hx)⟩
  rw [hk,add_sub_cancel_left,mul_div_cancel_right₀ _ pi_ne_zero] at mem
  exact mem_iUnion₂.mpr ⟨k,⟨by exact_mod_cast (Int.floor_le a).trans mem.1,
    by exact_mod_cast mem.2.trans (Int.le_ceil b)⟩,hx,show θ i x - k * π = α by linarith⟩

end
end Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.Angles
